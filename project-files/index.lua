-- 高考俄语单词 · InkApp（InkApp API 2.x / X4 Pro 480x800）
-- 本地词库：data/words_*.json（1404 词）+ data/contexts_*.json（1409 条语境卡）
-- 无联网请求；进度存 ctx.storage 私有文件；设置与今日统计存 ctx.state。
--
-- 目标设备 X4 Pro：只有 up / down / back 三个实体键 + 触摸屏，所以所有
-- 操作都要有触摸入口，实体键只做辅助。

-- 六册书的文件名、显示名和册数
local BOOK_KEY  = { "qinianji", "banianji", "jiunianji", "bixiu1", "bixiu2", "bixiu3" }
local BOOK_NAME = { "七年级", "八年级", "九年级", "必修一", "必修二", "必修三" }
local NBOOK = 6

-- 间隔重复：认识一次升一级，间隔按 1-3-7-14-30-60 天
-- 间隔与组卡参数收在一张表里：顶层局部变量有 200 个上限，集中放更省名额
local K = {
  interval = { 1, 3, 7, 14, 30, 60 }, -- 认识一次升一级，间隔按这张表
  max_lvl = 6,
  daily_goal = 20,     -- 每日学习目标张数的默认值（用户可在设置里改）
  new_per_session = 10, -- 每组最多带几个新词
  due_cap = 80,         -- 单组最多复习多少张
  lapse_cap = 16,       -- 一组里最多插几张「曾经不认识」的老词
  requeue_max = 2,      -- 答错的词在本组内再出现几次
  requeue_gap = 5,      -- 再出现时往后隔几张
}

-- 俄语重音 U+0301 不是所有字体都有。带重音的文字才把 U+0301 加进 sample，
-- 迫使宿主选能画重音的字体；不带重音的中文还能用回首选 TTF。
local ACCENT = "\204\129" -- U+0301 组合尖音符的 UTF-8 字节

local B36 = "0123456789abcdefghijklmnopqrstuvwxyz"

local ctx_ref          -- 保留 ctx，方便辅助函数
local fonts, F = nil, {}
local font                      -- 前向声明：on_load 里就要预开字号
local words, ctxs = {}, {}   -- 当前册的词表 / 语境卡
local prog = {}              -- prog.w = 单词进度串，prog.c = 语境进度串
local queue = {}             -- 本次一组要过的卡片（数组，元素为序号）

-- 界面状态（不存盘的部分）：零散状态收在一张表里，少占局部变量名额
local ST = {
  flipped = false, tmp_goal = 20, set_page = 1,
  unk_i = nil, unk_ret = nil, unk_page = 1, unk_mode = nil, unk_tab = 1,
  cold_active = false, clock_timer = nil, schedule_minute = nil,
  tmp_lf = 1, tmp_lt = 1, confirm_kind = nil, confirm_i = nil,
  -- 长按例句里的词：荧光笔高亮 + 这个词的释义浮层
  pick_word = nil,   -- 高亮出来的词（原样，带重音）
  pick_box = nil,    -- 高亮词在屏幕上的位置 {x, y, w, h}
  pick_entry = nil,  -- 查到的那张词条
  pick_book = nil,   -- 词条所在册（数字）
  pick_idx = nil,    -- 词条在该册里的序号
  pick_total = nil,  -- 该册单词总数
  pick_none = false, -- 词库和生词本里都没有它
}

local screen = "card"        -- card | loading | menu | done | lesson | unknown | unkcard | goal | feedback | error

-- 单词本：状态放在一张表里，少占主函数的局部变量名额
local WB = { book = 1, key = nil, words = nil, ex = nil, ex_key = nil,
  list = {}, dirty = true, page = 1, query = "", ed = nil,
  mx = 1, lf = 1, lt = 999, tlf = 1, tlt = 999,
  ci = nil, cpage = 1, cex = nil, tbook = 1, sel = {},
  box = { x = 0, y = 0, w = 0, h = 0 }, kbh = 0 }

-- 收起停靠键盘。停靠输入是宿主画在应用画面之上的一层，只要编辑没结束，
-- 那块 rect 就会被一直重画（占位提示也跟着留在屏幕上），所以离开单词本必须收掉
local function wb_end_edit()
  if WB.ed then
    WB.ed:close()
    WB.ed = nil
    return true
  end
  return false
end


-- ------------------------------------------------------------------
-- 小工具
-- ------------------------------------------------------------------

local function clamp(v, lo, hi)
  if v < lo then return lo elseif v > hi then return hi end
  return v
end

local function b36(n)
  n = math.floor(n)
  if n <= 0 then return "000" end
  local s = ""
  while n > 0 do
    local d = n % 36
    s = string.sub(B36, d + 1, d + 1) .. s
    n = (n - d) // 36
  end
  while #s < 3 do s = "0" .. s end
  if #s > 3 then s = string.sub(s, #s - 2) end
  return s
end

local function b36_1(n)
  n = clamp(math.floor(n), 0, 35)
  return string.sub(B36, n + 1, n + 1)
end

-- 进度串：每张卡 5 字节 = 等级(0-9) + 到期日(base36 三位) + 难度系数 ease(base36 一位)
-- 旧存档是每卡 4 字节，读入时自动升级（见 prog_pad）。
local PROG_REC, OLD_REC = 5, 4
local DEFAULT_EASE = 24          -- 1.30 + 0.05 × 24 = 2.50，SM-2 的初始难度
local EASE_MIN, EASE_MAX = 0, 35 -- 1.30 – 3.05

local function ease_value(idx)
  return 1.30 + 0.05 * (idx or DEFAULT_EASE)
end

local function ease_index(v)
  return clamp(math.floor((v - 1.30) / 0.05 + 0.5), EASE_MIN, EASE_MAX)
end

-- 下一次间隔 = 基准表 × 难度系数 / 2.5，四舍五入，至少一天
local function interval_days(lvl, ease_idx)
  local base = K.interval[clamp(lvl, 1, K.max_lvl)]
  local days = math.floor(base * ease_value(ease_idx) / 2.5 + 0.5)
  if days < 1 then days = 1 end
  return days
end

local function prog_get(blob, i)
  local p = (i - 1) * PROG_REC + 1
  if #blob < p + PROG_REC - 1 then return 0, 0, DEFAULT_EASE end
  local lvl = tonumber(string.sub(blob, p, p)) or 0
  local due = tonumber(string.sub(blob, p + 1, p + 3), 36) or 0
  local ease = tonumber(string.sub(blob, p + 4, p + 4), 36) or DEFAULT_EASE
  return lvl, due, ease
end

local function prog_size(n) return n * PROG_REC end

-- 旧格式（4 字节）逐条转成新格式，缺的卡按「没学过」补齐
local function prog_pad(blob, n)
  blob = blob or ""
  local want = n * PROG_REC
  if #blob == want then return blob end
  local old = (#blob == n * OLD_REC)
  local out = {}
  for i = 1, n do
    local lvl, due, ease = 0, 0, DEFAULT_EASE
    if old then
      local p = (i - 1) * OLD_REC + 1
      lvl = tonumber(string.sub(blob, p, p)) or 0
      due = tonumber(string.sub(blob, p + 1, p + 3), 36) or 0
    else
      local p = (i - 1) * PROG_REC + 1
      if #blob >= p + PROG_REC - 1 then
        lvl = tonumber(string.sub(blob, p, p)) or 0
        due = tonumber(string.sub(blob, p + 1, p + 3), 36) or 0
        ease = tonumber(string.sub(blob, p + 4, p + 4), 36) or DEFAULT_EASE
      end
    end
    out[i] = string.sub(tostring(clamp(math.floor(lvl), 0, 9)), 1, 1)
      .. b36(clamp(due, 0, 46655)) .. b36_1(ease)
  end
  return table.concat(out)
end

local function prog_set(blob, i, lvl, due, ease)
  local p = (i - 1) * PROG_REC + 1
  if #blob < p + PROG_REC - 1 then
    blob = blob .. string.rep("0", p + PROG_REC - 1 - #blob)
  end
  return string.sub(blob, 1, p - 1)
    .. string.sub(tostring(clamp(math.floor(lvl), 0, 9)), 1, 1)
    .. b36(clamp(due, 0, 46655))
    .. b36_1(ease or DEFAULT_EASE)
    .. string.sub(blob, p + PROG_REC)
end

local function today()
  local t = ctx_ref.clock:now()
  local sec = t.local_sec or t.epoch_sec
  if not sec then return 0 end
  return sec // 86400
end

-- 今天过过的卡：同一张卡在组里重复出现只算一张，避免目标被重复次数灌水
local function seen_str(s, mode, bi, n)
  s.seen = s.seen or {}
  local key = ((mode == "word") and "w" or "c") .. bi
  local v = s.seen[key]
  if type(v) ~= "string" then v = "" end
  if #v > n then v = v:sub(1, n) end
  if #v < n then v = v .. string.rep("0", n - #v) end
  s.seen[key] = v
  return v, key
end

-- 今天过过的卡：按册存一条位串，同一张卡在组里重复出现只算一张
local function mark_seen(ctx, mode, i)
  local s = ctx.state
  local bi, n
  if pool_active and mode == s.mode and type(pool_counts) == "table" then
    bi, n = 0, 0
    for b = 1, NBOOK do n = n + pool_counts[b] end
  else
    bi = s.book or 1
    n = (mode == "word") and #words or #ctxs
  end
  if n <= 0 or i < 1 or i > n then return false end
  local v, key = seen_str(s, mode, bi, n)
  if v:sub(i, i) == "1" then return false end
  s.seen[key] = v:sub(1, i - 1) .. "1" .. v:sub(i + 1)
  s.seen_n = (s.seen_n or 0) + 1
  s.done = s.seen_n
  return true
end

-- 目标达成时的小提示：卡片界面顶部浮一块黑底白字，过几秒自己收起
local goal_flash = false
local flash_msg = "已完成当天任务"
local flash_gen = 0

local function show_flash(ctx, msg)
  if msg then flash_msg = msg end
  goal_flash = true
  flash_gen = flash_gen + 1
  local mine = flash_gen
  ctx:after(3200, function(c)
    if mine == flash_gen then
      goal_flash = false
      c:invalidate()
    end
  end)
end

-- 今天完成目标了吗？完成才记「背单词天数」和「连续天数」
local function mark_goal(ctx)
  local s = ctx.state
  local d = today()
  local goal = s.goal or K.daily_goal
  if (s.done or 0) < goal then return end
  if s.met_day == d then return end
  s.met_day = d
  s.days_total = (s.days_total or 0) + 1
  if s.met_last == d - 1 or s.met_last == d then
    s.streak = (s.streak or 0) + 1
  else
    s.streak = 1
  end
  s.met_last = d
  ctx:save_state()
  -- 弹一个小提示，但不打断、不切界面：想多背几张可以接着背
  show_flash(ctx, "已完成当天任务 · 继续背也可以")
end

-- 当前连续天数：昨天或今天达成过才继续算，否则归零
local function streak_now()
  local s = ctx.state
  local d = today()
  if s.met_last == d or s.met_last == d - 1 then
    return s.streak or 0
  end
  return 0
end

-- 词头：去掉变格 / 变位提示，只留主词形
local function headword(s)
  if not s then return "" end
  local cut = s:find("[,/;]")
  local h = cut and s:sub(1, cut - 1) or s
  h = h:gsub("%s+$", "")
  return h
end

-- 俄语归一化：去重音、还原 ó/á 这类拉丁重音字母、转小写、ё→е
local function norm_ru(s)
  s = tostring(s or "")
  s = s:gsub("\204\129", ""):gsub("ó", "o"):gsub("á", "a")
  local out = {}
  local i = 1
  while i <= #s do
    local b1 = s:byte(i)
    if b1 < 0x80 then
      if b1 >= 65 and b1 <= 90 then b1 = b1 + 32 end
      out[#out + 1] = string.char(b1)
      i = i + 1
    elseif b1 < 0xE0 then
      local b2 = s:byte(i + 1) or 0
      local cp = ((b1 - 0xC0) << 6) | (b2 - 0x80)
      if cp >= 0x410 and cp <= 0x42F then
        cp = cp + 0x20
      elseif cp == 0x401 then
        cp = 0x451
      end
      if cp == 0x451 then cp = 0x435 end -- ё → е
      out[#out + 1] = string.char(0xC0 | (cp >> 6), 0x80 | (cp & 0x3F))
      i = i + 2
    elseif b1 < 0xF0 then
      out[#out + 1] = s:sub(i, i + 2) -- 3 字节（破折号、省略号等）原样保留
      i = i + 3
    else
      out[#out + 1] = s:sub(i, i + 3)
      i = i + 4
    end
  end
  return table.concat(out)
end

-- 连字符也算词内字符：по-ру́сски、чуть-чуть、как-то 都是一个词
local function is_word_byte(b)
  return b >= 0x80 or (b >= 48 and b <= 57) or b == 45
    or (b >= 65 and b <= 90) or (b >= 97 and b <= 122)
end

-- 词干匹配：允许变格/变位尾巴不同、重音位置不同，但不要匹配只是同前缀的另一个词
local function stem_match(a, b)
  if a == b then return true end
  local n = math.min(#a, #b)
  local l = 0
  while l < n and a:byte(l + 1) == b:byte(l + 1) do l = l + 1 end
  return l >= 6 and l >= n - 2
end

-- 在句子里找第一个与 target 词干匹配的词，返回起止字节位置
local function find_word(sentence, target)
  local i = 1
  while i <= #sentence do
    if is_word_byte(sentence:byte(i)) then
      local j = i
      while j <= #sentence and is_word_byte(sentence:byte(j)) do j = j + 1 end
      if stem_match(norm_ru(sentence:sub(i, j - 1)), target) then
        return i, j
      end
      i = j
    else
      i = i + 1
    end
  end
  return nil
end

-- 查词用的折叠：去重音、小写、ё→е，并把西里尔词里混进来的拉丁形近字母折回去
local LOOK = {
  ["a"] = "а", ["c"] = "с", ["e"] = "е", ["o"] = "о", ["p"] = "р",
  ["x"] = "х", ["y"] = "у", ["k"] = "к", ["m"] = "м", ["t"] = "т",
  ["h"] = "н", ["b"] = "в",
}

local function fold_ru(s)
  s = norm_ru(s or "")
  local out = {}
  for i = 1, #s do
    local c = s:sub(i, i)
    out[#out + 1] = LOOK[c] or c
  end
  return table.concat(out)
end

-- 剥掉词首尾的标点：引号、括号、破折号、逗号点号，都留作词与词的分隔
local function word_trim(w)
  local a, b = 1, #w
  local function is_punct(c)
    local cp = c
    if cp < 0x80 then return not ((cp >= 48 and cp <= 57) or (cp >= 65 and cp <= 90)
      or (cp >= 97 and cp <= 122) or cp == 45) end
    if cp == 0xCC then return false end
    if cp >= 0xD0 and cp <= 0xD1 then return false end
    return true
  end
  while a <= b do
    local c = w:byte(a)
    local len = 1
    if c >= 240 then len = 4 elseif c >= 224 then len = 3 elseif c >= 192 then len = 2 end
    if c == 0xCC or c == 0x81 then break end
    if is_punct(c) then a = a + len else break end
  end
  while b >= a do
    local st = b
    while st > a and w:byte(st) >= 0x80 and w:byte(st) < 0xC0 do st = st - 1 end
    local c = w:byte(st)
    if is_punct(c) then b = st - 1 else break end
  end
  if a > b then return "" end
  return w:sub(a, b)
end

-- UTF-8 解码成码位数组。俄语每字 2 字节，不能按字节数算「几个字母」
local function u32(s)
  local out, i, n = {}, 1, #s
  while i <= n do
    local b = s:byte(i)
    if not b then break end
    if b < 0x80 then
      out[#out + 1] = b
      i = i + 1
    elseif b < 0xE0 then
      out[#out + 1] = ((b - 0xC0) << 6) | ((s:byte(i + 1) or 0x80) - 0x80)
      i = i + 2
    elseif b < 0xF0 then
      out[#out + 1] = ((b - 0xE0) << 12) | (((s:byte(i + 1) or 0x80) - 0x80) << 6)
        | ((s:byte(i + 2) or 0x80) - 0x80)
      i = i + 3
    else
      out[#out + 1] = 0x3F
      i = i + 4
    end
  end
  return out
end

local function u32str(t)
  local out = {}
  for i = 1, #t do
    local cp = t[i]
    if cp < 0x80 then
      out[#out + 1] = string.char(cp)
    elseif cp < 0x800 then
      out[#out + 1] = string.char(0xC0 | (cp >> 6), 0x80 | (cp & 0x3F))
    else
      out[#out + 1] = string.char(0xE0 | (cp >> 12), 0x80 | ((cp >> 6) & 0x3F), 0x80 | (cp & 0x3F))
    end
  end
  return table.concat(out)
end

-- 句中的词和词条原形是不是同一个词（允许变格 / 变位、重音移动）
-- 一律按码位比，且只在不同长度相差很少、共同词干够长时才算，
-- 这样 ма́ма 不会再对上 май / ма́ло。返回 3 = 完全一致，2 = 同一词干，0 = 不是。
local function word_score(cand, target)
  if cand == target then return 3 end
  local a, b = u32(cand), u32(target)
  local na, nb = #a, #b
  local short = na < nb and na or nb
  local long = na > nb and na or nb
  -- 四个字母以下的词只认完全一致：ма́ма 不能对上 май、ма́ло
  if short < 4 then return 0 end
  local p = 0
  while p < short and a[p + 1] == b[p + 1] do p = p + 1 end
  local tail = long - p
  -- 一个是另一个的词干加词尾：стол / столы、уро́к / уро́ков、па́рк / па́рке
  if p == short and tail <= 3 then return 2 end
  -- 只差最后一个字母：кни́га / кни́гу、ма́ма / ма́мы
  if p >= short - 1 and tail <= 1 then return 2 end
  return 0
end

-- 在句子里找要挖掉的那个词，返回起止字节位置
local function locate(sentence, form)
  if not form or form == "" then return nil end
  local targets = {}
  local f = form:gsub("%s*[,;/].*$", "")
  -- 短语（до сих пор、час пик、как раз）在句子里通常只挖其中一个词，长的优先
  for w in f:gmatch("%S+") do
    local wf = fold_ru(w)
    if #wf >= 3 then targets[#targets + 1] = wf end
  end
  targets[#targets + 1] = fold_ru(f)
  local best_i, best_j, best_s = nil, nil, 0
  local i = 1
  while i <= #sentence do
    if is_word_byte(sentence:byte(i)) then
      local j = i
      while j <= #sentence and is_word_byte(sentence:byte(j)) do j = j + 1 end
      local raw = word_trim(sentence:sub(i, j - 1))
      local cands = { fold_ru(raw) }
      -- чуть-чуть、по-ру́сски 这种带连字符的词，拆开也要能和单个词对上
      if raw:find("-", 1, true) then
        for part in raw:gmatch("[^-]+") do
          cands[#cands + 1] = fold_ru(part)
        end
      end
      for c = 1, #cands do
        for k = 1, #targets do
          local sc = word_score(cands[c], targets[k])
          if sc > best_s then best_i, best_j, best_s = i, j, sc end
          if sc == 3 then break end
        end
        if best_s == 3 then break end
      end
      if best_s == 3 then break end
      i = j
    else
      i = i + 1
    end
  end
  if best_s >= 2 then return best_i, best_j end
  return nil
end

-- 把句子里目标词挖成下划线。form 可以是原形，句子里是变格 / 变位形式；
-- 也可以是「в сре́ду」这种多词短语，那就只挖其中最长的那个词。
local function blanked(sentence, form, hw)
  if not sentence or sentence == "" then return "", false end
  local i, j = locate(sentence, hw)
  if not i then i, j = locate(sentence, form) end
  if i then
    return sentence:sub(1, i - 1) .. "______" .. sentence:sub(j), true
  end
  return sentence, false
end

-- ------------------------------------------------------------------
-- 数据与进度
-- ------------------------------------------------------------------

local loaded_key = nil -- "word1" / "ctx3" / "pool"，只保留当前册的一份数据
local load_err = nil    -- 词库读取失败时记下文件名，界面显示错误而不是「完成」

-- 「全部 6 本」的单词池：把 6 册单词压成一份只含卡片字段的表（语境卡仍按册轮换）。
-- 一次只解码一册，复制需要的字段后丢掉原表，峰值内存 ≈ 池 + 一册。
local pool_active = false
local pool_counts, pool_off_bytes, pool_off_chars = nil, nil, nil
local unk_pool = nil
local pool_dirty = {}
local build_word_pool, build_ctx_pool, build_pool_prog, save_pool_prog -- 定义在后面

local function read_json(ctx, name)
  local raw, err = ctx.package:read(name)
  if not raw then
    load_err = name
    ctx.log:warn("读取失败 " .. name .. " " .. tostring(err))
    return {}
  end
  local ok, data = pcall(function() return ctx.json:decode(raw) end)
  if not ok or type(data) ~= "table" then
    load_err = name
    ctx.log:error("解析失败 " .. name)
    return {}
  end
  return data
end


-- 词库按 TSV 逐行读：一个 146 KB 的 JSON 要整个 decode，真机上太贵
-- （这一步不能分段，容易超过单次回调时限）。TSV 只按行切、按制表符分列，
-- 每行都是独立的一小段，成本随行数线性增长，也不会分配大量中间表。
-- 词库的列顺序（TSV 第一行是列名，这里按同一顺序取）
local COLS = {
  word = { "russian", "chinese", "pos", "lesson", "usageNotes", "formsNote",
           "gender", "exampleRu", "exampleZh", "example2Ru", "example2Zh" },
  ctx  = { "form", "ru", "sentence", "translation", "trap", "zh" },
}

local function split_tab(line)
  local out, i, n = {}, 1, #line
  while true do
    local p = line:find("\t", i, true)
    if not p then
      out[#out + 1] = line:sub(i)
      break
    end
    out[#out + 1] = line:sub(i, p - 1)
    i = p + 1
  end
  return out
end

-- 读一个 TSV 词库；返回数组，每项是一张表
local function read_rows(ctx, name, cols)
  local raw, err = ctx.package:read(name)
  if not raw then
    load_err = name
    ctx.log:warn("读取失败 " .. name .. " " .. tostring(err))
    return {}
  end
  local out = {}
  local first = true
  for line in raw:gmatch("[^\n]+") do
    if first then
      first = false                    -- 第一行是列名，跳过
    else
      if #line > 1 then
        local cells = split_tab(line)
        local it = {}
        for c = 1, #cols do it[cols[c]] = cells[c] or "" end
        local ls = tonumber(it.lesson)
        if ls then it.lesson = ls end
        if it.lesson == "" then it.lesson = nil end
        out[#out + 1] = it
      end
    end
  end
  raw = nil
  return out
end


-- 只保留一份数据：换册 / 换模式时重新读，旧表交给 GC
local function ensure(ctx, mode, bi)
  if pool_active then return end
  local key = mode == "word" and ("w" .. bi) or ("c" .. bi)
  if loaded_key == key then return end
  load_err = nil
  if mode == "word" then
    ctxs = {}
    words = read_rows(ctx, "words_" .. BOOK_KEY[bi] .. ".tsv", COLS.word)
  else
    words = {}
    ctxs = read_rows(ctx, "contexts_" .. BOOK_KEY[bi] .. ".tsv", COLS.ctx)
  end
  -- 单册也标上册号：卡片上就能看到「七年级 · 名词 · 第 1 课」，
  -- 不必等六册合并完成才显示册名
  local list = (mode == "word") and words or ctxs
  for i = 1, #list do list[i].book = bi end
  loaded_key = key
  if ctx.gc then ctx.gc:collect() end
end

local function load_words(ctx, bi) ensure(ctx, "word", bi) end
local function load_ctxs(ctx, bi) ensure(ctx, "ctx", bi) end

local function prog_file(mode, bi)
  return (mode == "word" and "w" or "c") .. bi .. ".prog"
end

local function load_prog(ctx, mode, bi)
  if pool_active then build_pool_prog(ctx, mode); return end
  local ok, blob = pcall(function() return ctx.storage:read(prog_file(mode, bi)) end)
  local n = 0
  if mode == "word" then n = #words else n = #ctxs end
  if not ok or type(blob) ~= "string" then blob = "" end
  prog[mode] = prog_pad(blob, n)
end

local function save_prog(ctx, mode)
  if pool_active then save_pool_prog(ctx, mode); return end
  local blob = prog[mode]
  if not blob or blob == "" then return end
  local ok, err = ctx.storage:write(prog_file(mode, ctx_ref.state.book), blob)
  if not ok then ctx.log:warn("存进度失败 " .. tostring(err)) end
end

local function max_lesson()
  local m = 1
  for i = 1, #words do
    local l = words[i].lesson
    if l and l > m then m = l end
  end
  return m
end

-- 当前卡是否落在选定的课次范围内。语境卡没有课次，永远算在内。
local function lesson_ok(i)
  local s = ctx.state
  if s.mode ~= "word" or s.scope == "all" then return true end
  local l = words[i] and words[i].lesson or 0
  return l >= (s.lf or 1) and l <= (s.lt or 999)
end

-- 「不认识」标记：按册存在 ctx.state 里，每张卡一个字符，很小。
-- 答「不认识」置 1，之后答「认识」清 0，所以列表反映的是当前还不认识的词。
local function unk_key(mode, bi)
  return (mode == "word" and "w" or "c") .. bi
end

local function unk_get(s, mode, bi, n)
  s.unk = s.unk or {}
  local key = unk_key(mode, bi)
  local v = s.unk[key]
  if type(v) ~= "string" then v = "" end
  if #v < n then
    v = v .. string.rep("0", n - #v)
  elseif #v > n then
    v = v:sub(1, n)
  end
  s.unk[key] = v
  return v
end

local function unk_set(s, mode, bi, i, val)
  local n = (mode == "word") and #words or #ctxs
  local v = unk_get(s, mode, bi, n)
  s.unk[unk_key(mode, bi)] = v:sub(1, i - 1) .. val .. v:sub(i + 1)
end

-- 往某一册的某一位置写生词标记：册和序号都显式给出，不依赖当前加载的是哪一册
local function unk_put(s, mode, bi, i, val, n)
  if n <= 0 or i < 1 or i > n then return end
  s.unk = s.unk or {}
  local key = unk_key(mode, bi)
  local v = s.unk[key]
  if type(v) ~= "string" then v = "" end
  if #v < n then v = v .. string.rep("0", n - #v) end
  if #v > n then v = v:sub(1, n) end
  s.unk[key] = v:sub(1, i - 1) .. val .. v:sub(i + 1)
end

-- 某册某位置现在是不是生词
local function unk_at(s, mode, bi, i, n)
  s.unk = s.unk or {}
  local v = s.unk[unk_key(mode, bi)]
  if type(v) ~= "string" or #v < i then return false end
  return v:sub(i, i) == "1"
end

local function unk_count(s, mode, bi)
  local n = (mode == "word") and #words or #ctxs
  local v = unk_get(s, mode, bi, n)
  local c = 0
  for i = 1, n do
    if v:sub(i, i) == "1" then c = c + 1 end
  end
  return c
end

-- 「已巩固」：曾经标过「不认识」、后来答对了的卡。按册存一条位串，和生词标记一样省地方。
local function fix_key(mode, bi)
  return "x" .. unk_key(mode, bi)
end

-- 取某册的已巩固位串，长度按 n 对齐（不依赖当前加载的是哪一册）
local function fix_raw(s, mode, bi, n)
  s.fix = s.fix or {}
  local key = fix_key(mode, bi)
  local v = s.fix[key]
  if type(v) ~= "string" then v = "" end
  if #v > n then v = v:sub(1, n) end
  if #v < n then v = v .. string.rep("0", n - #v) end
  s.fix[key] = v
  return v
end

-- 写入一条：i 在「全部 6 本」模式下是全池序号，换算成册内序号
local function set_fixed(ctx, mode, book, i, val)
  local s = ctx.state
  local n, li
  if pool_active and mode == s.mode then
    n = (type(pool_counts) == "table" and pool_counts[book]) or 0
    li = i - ((type(pool_off_chars) == "table" and pool_off_chars[book]) or 0)
  else
    n = (mode == "word") and #words or #ctxs
    li = i
  end
  if n <= 0 or li < 1 or li > n then return end
  local v = fix_raw(s, mode, book, n)
  s.fix[fix_key(mode, book)] = v:sub(1, li - 1) .. val .. v:sub(li + 1)
end

-- 某张卡现在是否属于「已巩固」
local function fix_at(s, mode, i)
  if pool_active and mode == s.mode and type(pool_off_chars) == "table" then
    for b = 1, NBOOK do
      local off, cnt = pool_off_chars[b], pool_counts[b]
      if i > off and i <= off + cnt then
        local v = fix_raw(s, mode, b, cnt)
        return v:sub(i - off, i - off) == "1"
      end
    end
    return false
  end
  local n = (mode == "word") and #words or #ctxs
  return fix_raw(s, mode, s.book, n):sub(i, i) == "1"
end

local function shuffle(t)
  for i = #t, 2, -1 do
    local j = math.random(i)
    t[i], t[j] = t[j], t[i]
  end
  return t
end

-- 词头首字母（去重音、小写后的第一个字符，Cyrillic 占两个字节）
local function item_letter(s)
  local n = norm_ru(headword(s))
  if n == "" then return "" end
  local i = 1
  while i <= #n do
    local b = n:byte(i)
    if b >= 0x80 then return n:sub(i, i + 1) end
    if b >= 97 and b <= 122 then return n:sub(i, i) end
    i = i + 1
  end
  return n:sub(1, 2)
end

-- 把 6 册单词压成一个池；一次只解码一册，复制卡片需要的字段后丢掉原表
build_word_pool = function(ctx)
  local pool = {}
  local counts = {}
  for b = 1, NBOOK do
    local data = read_rows(ctx, "words_" .. BOOK_KEY[b] .. ".tsv", COLS.word)
    counts[b] = #data
    for i = 1, #data do
      local it = data[i]
      pool[#pool + 1] = {
        book = b,
        li = i,
        russian = it.russian or "",
        chinese = it.chinese or "",
        pos = it.pos or "",
        lesson = it.lesson,
        usageNotes = it.usageNotes or "",
        formsNote = it.formsNote or "",
        letter = item_letter(it.russian),
      }
    end
    data = nil
    if ctx.gc then ctx.gc:collect() end
  end
  words = pool
  ctxs = {}
  pool_counts = counts
  if ctx.gc and ctx.gc.count then
    ctx.log:info("pool " .. #words .. " items, heap " .. tostring(ctx.gc:count()))
  end
  pool_active = true
  loaded_key = "pool"
end

-- 语境卡的合并池：6 册 1409 条，课次/首字母来自 ctx_index.json
build_ctx_pool = function(ctx)
  local idx = read_json(ctx, "ctx_index.json")
  local meta = (type(idx) == "table" and type(idx.books) == "table") and idx.books or {}
  local pool, counts = {}, {}
  for b = 1, NBOOK do
    local data = read_rows(ctx, "contexts_" .. BOOK_KEY[b] .. ".tsv", COLS.ctx)
    counts[b] = #data
    local m = meta[b] or {}
    local lessons = m.lessons or {}
    local letters = m.letters or {}
    for i = 1, #data do
      local it = data[i]
      pool[#pool + 1] = {
        book = b,
        form = it.form or "",
        sentence = it.sentence or "",
        translation = it.translation or "",
        trap = it.trap or "",
        zh = it.zh or "",
        lesson = lessons[i] or 999,
        letter = letters[i] or "",
      }
    end
    data = nil
    if ctx.gc then ctx.gc:collect() end
  end
  ctxs = pool
  words = {}
  pool_counts = counts
  pool_active = true
  loaded_key = "pool"
  if ctx.gc and ctx.gc.count then
    ctx.log:info("pool(ctx) " .. #ctxs .. " items, heap " .. tostring(ctx.gc:count()))
  end
end

-- 6 册进度拼成一条平铺的进度串；不认识的标记也拼成一条
-- 六册合并成功与否：内存不够时不要让整个应用退出，退回单册模式
local POOL = { ok = true }

POOL.try = function(ctx, mode, bi)
  if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
  local ok, err = pcall(function()
    if mode == "word" then build_word_pool(ctx) else build_ctx_pool(ctx) end
  end)
  if ok then POOL.ok = true; return true end
  -- 真机内存不够时会在这里抛错：清干净、退回单册，至少还能背
  POOL.ok = false
  pool_active = false
  loaded_key = nil
  words, ctxs = {}, {}
  pool_counts, pool_off_bytes, pool_off_chars = nil, nil, nil
  if ctx.gc then ctx.gc:collect() end
  ctx.log:warn("合并六册失败，退回单册 " .. tostring(err))
  return false
end

-- 合并模式不可用时，把状态改回「按册」并重读当前那一本
POOL.fallback = function(ctx)
  local s = ctx.state
  s.scope = "book"
  s.book = clamp(s.book or 1, 1, NBOOK)
  pool_active = false
  loaded_key = nil
  if ctx.gc then ctx.gc:collect() end
  pcall(function()
    if s.mode == "word" then load_words(ctx, s.book) else load_ctxs(ctx, s.book) end
  end)
  pcall(function() load_prog(ctx, s.mode, s.book) end)
  if ctx.gc then ctx.gc:collect() end
end

build_pool_prog = function(ctx, mode)
  if type(pool_counts) ~= "table" then return end
  local parts = {}
  local offb, offc = {}, {}
  local ob, oc = 0, 0
  for b = 1, NBOOK do
    local n = pool_counts[b]
    offb[b], offc[b] = ob, oc
    local ok, blob = pcall(function() return ctx.storage:read(prog_file(mode, b)) end)
    if not ok or type(blob) ~= "string" then blob = "" end
    parts[#parts + 1] = prog_pad(blob, n)
    ob = ob + n * PROG_REC
    oc = oc + n
  end
  prog[mode] = table.concat(parts)
  pool_off_bytes, pool_off_chars = offb, offc
  pool_dirty = {}
  local us = {}
  for b = 1, NBOOK do
    us[#us + 1] = unk_get(ctx.state, mode, b, pool_counts[b])
  end
  unk_pool = table.concat(us)
end

-- 只写改动过的那几册，避免每 8 张卡写 6 个文件
save_pool_prog = function(ctx, mode)
  if not pool_active or type(pool_counts) ~= "table" then return end
  local blob = prog[mode] or ""
  local u = unk_pool or ""
  for b = 1, NBOOK do
    if pool_dirty[b] then
      local n = pool_counts[b]
      local startb = (pool_off_bytes[b] or 0) + 1
      local part = blob:sub(startb, startb + n * PROG_REC - 1)
      local ok, err = ctx.storage:write(prog_file(mode, b), part)
      if not ok then ctx.log:warn("存进度失败 " .. tostring(err)) end
      local startc = (pool_off_chars[b] or 0) + 1
      ctx.state.unk[unk_key(mode, b)] = u:sub(startc, startc + n - 1)
      pool_dirty[b] = nil
    end
  end
end

local function pool_unk_count(mode)
  local u = unk_pool or ""
  local n = (mode == "word") and #words or #ctxs
  local c = 0
  for i = 1, n do
    if u:sub(i, i) == "1" then c = c + 1 end
  end
  return c
end

local function count_due(mode, bi)
  local n, due_n = 0, 0
  local blob = prog[mode] or ""
  if mode == "word" then n = #words else n = #ctxs end
  local d = today()
  for i = 1, n do
    local lvl, due = prog_get(blob, i)
    if lvl > 0 and due <= d and lesson_ok(i) then due_n = due_n + 1 end
  end
  return due_n
end

-- 当前范围里以前答错过、现在还没掌握（等级 ≤ 2）的卡数
local function count_leech(mode)
  local blob = prog[mode] or ""
  local n = (mode == "word") and #words or #ctxs
  local c = 0
  for i = 1, n do
    local lvl = prog_get(blob, i)
    if lvl > 0 and lvl <= 2 and lesson_ok(i) then c = c + 1 end
  end
  return c
end

-- 这一册还有没有要过的卡：只看进度文件，不加载词库。没有进度文件 = 全新。
local function book_work(ctx, mode, bi)
  local ok, blob = pcall(function() return ctx.storage:read(prog_file(mode, bi)) end)
  if not ok or type(blob) ~= "string" or #blob < 4 then return true end
  local n = #blob // PROG_REC
  local d = today()
  for i = 1, n do
    local lvl, due = prog_get(blob, i)
    if lvl == 0 or due <= d then return true end
  end
  return false
end

-- ------------------------------------------------------------------
-- 组装一组卡片
-- ------------------------------------------------------------------

local requeued = {}   -- 本组里每张卡已经「再练」过几次

local function build_queue(ctx)
  local s = ctx.state
  local mode = s.mode
  local blob = prog[mode] or ""
  local n = (mode == "word") and #words or #ctxs
  local d = today()
  local dueList, newList, leechList = {}, {}, {}
  local unk = pool_active and (unk_pool or "") or unk_get(s, mode, s.book, n)

  for i = 1, n do
    if lesson_ok(i) then
      local lvl, due = prog_get(blob, i)
      if lvl > 0 then
        if due <= d then
          dueList[#dueList + 1] = { i = i, due = due }
        elseif lvl <= 2 or unk:sub(i, i) == "1" then
          -- 曾经答错、还没掌握的词：即使没到期也拉进来一起过（可在设置里关掉）
          leechList[#leechList + 1] = { i = i, due = due }
        end
      else
        newList[#newList + 1] = { i = i }
      end
    end
  end

  local order = "lesson"
  if s.scope == "all" then
    if mode == "word" then
      order = s.order or "lesson"
    else
      order = s.ctx_order or "lesson"
    end
  end

  local list = (mode == "word") and words or ctxs
  local function lesson_of(i)
    local it = list[i]
    return tonumber(it and it.lesson) or 0
  end
  local function letter_of(i)
    local it = list[i]
    if it and it.letter and it.letter ~= "" then return it.letter end
    local src = it and (it.russian or it.ru) or ""
    return norm_ru(headword(src))
  end
  local function sort_lesson(list)
    table.sort(list, function(a, b)
      local la, lb = lesson_of(a.i), lesson_of(b.i)
      if la ~= lb then return la < lb end
      return a.i < b.i
    end)
  end
  local function sort_alpha(list)
    table.sort(list, function(a, b)
      local xa, xb = letter_of(a.i), letter_of(b.i)
      if xa ~= xb then return xa < xb end
      return a.i < b.i
    end)
  end
  local function order_list(list)
    if order == "random" then
      shuffle(list)
    elseif order == "alpha" then
      sort_alpha(list)
    else
      sort_lesson(list)
    end
  end

  -- 记忆算法：到期卡优先。随机模式先按到期日挑出最该复习的一批，再打乱顺序。
  if order == "random" then
    table.sort(dueList, function(a, b)
      if a.due ~= b.due then return a.due < b.due end
      return a.i < b.i
    end)
  else
    order_list(dueList)
  end

  -- 本组张数：跟着「每日目标」剩下的额度和到期卡走
  local goal = s.goal or K.daily_goal
  local group_cap = tonumber(s.group_cap) or 0
  local left = goal - (s.done or 0)
  local cap
  if left > 0 then
    cap = math.min(left, K.due_cap)
  else
    cap = math.min(goal, K.due_cap)   -- 目标已达成，允许再练一组
  end
  if group_cap > 0 and cap > group_cap then cap = group_cap end
  if cap < 1 then cap = 1 end

  local picked = {}
  local take = math.min(#dueList, cap)
  for k = 1, take do picked[k] = dueList[k] end
  if order == "random" then shuffle(picked) end

  order_list(leechList)
  order_list(newList)
  local new_room = math.min(#newList, math.max(K.new_per_session, cap // 2), 30)
  -- 每天新词上限：今天已经引入的新卡数吃掉额度，0 = 不限
  local new_cap = tonumber(s.new_cap) or 10
  if new_cap > 0 then
    local today_new = (s.new_day == d) and (s.new_n or 0) or 0
    local room = new_cap - today_new
    if room < 0 then room = 0 end
    if new_room > room then new_room = room end
  end

  -- 混词复习：到期 / 待巩固 / 新词按 2:1:1 轮着排，一组里有旧有新，
  -- 不会开头连着一片到期卡、最后才堆一堆新词。哪一类用完了就自动让位。
  queue = {}
  if s.recall ~= false then
    local lapse = {}
    for k = 1, math.min(#leechList, K.lapse_cap) do lapse[k] = leechList[k] end
    local fresh = {}
    for k = 1, new_room do fresh[k] = newList[k] end
    local groups = { picked, lapse, fresh }
    local idx = { 1, 1, 1 }
    local weight = { 2, 1, 1 }
    while #queue < cap do
      local moved = false
      for gi = 1, 3 do
        for _ = 1, weight[gi] do
          local g = groups[gi]
          if idx[gi] <= #g and #queue < cap then
            queue[#queue + 1] = g[idx[gi]].i
            idx[gi] = idx[gi] + 1
            moved = true
          end
        end
      end
      if not moved then break end
    end
  else
    -- 只按计划：到期卡在前，新词补后面的空位
    for k = 1, #picked do queue[#queue + 1] = picked[k].i end
    local added = 0
    for k = 1, #newList do
      if added >= new_room or #queue >= cap then break end
      queue[#queue + 1] = newList[k].i
      added = added + 1
    end
  end

  while #queue > cap do table.remove(queue) end

  requeued = {}
  s.qpos = 1
  s.qlen = #queue
end

-- 炒冷饭：把当前生词本里「还没记住」的全部卡排成一组，不看每日目标、不看到期日
local function build_cold(ctx, mode)
  local s = ctx.state
  local arr = (mode == "word") and words or ctxs
  local n = #arr
  local v = pool_active and (unk_pool or "") or unk_get(s, mode, s.book, n)
  local q = {}
  for i = 1, n do
    if v:sub(i, i) == "1" then q[#q + 1] = i end
  end
  -- 打乱一次，每次炒冷饭的顺序都不一样，避免按列表顺序死记
  shuffle(q)
  queue = q
  requeued = {}
  s.qpos = 1
  s.qlen = #queue
  return #q
end

-- ------------------------------------------------------------------
-- 生命周期
-- ------------------------------------------------------------------

-- 载入器：把读词库、组卡这类重活放在单独的回调里做。
-- 真机上一轮回调超时会被直接结束（pcall 也拦不住），所以宁肯多一次重绘也要分开。
local LOAD = { busy = false, q = {}, slice_rows = 120,
  -- 需要预开的字号：真机上首次开某字号要读存储卡，一次只开一个
  warm_px = { 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40, 44, 46, 48, 52 } }

-- ===== 载入器：按「毫秒」切片，不按册数切 =====
-- 真机上读存储卡、解 JSON、开字体都说不准要多久，按册切分在慢卡上照样超时。
-- 改成：每次回调只干一小段时间（默认 350ms），到点就交还控制权，
-- 下一帧接着干。这样无论卡多慢都不会让某一次回调超过系统时限。

-- ===== 启动策略：先能用，再后台合并 =====
-- 以前启动时要先把六册（近 1 MB）全解码、全合并，真机上这一步就可能超过
-- 系统给单次回调的时限，看门狗直接把应用结束（pcall 拦不住超时）。
-- 现在分两步：
--   1) 只读「当前这一册」（约 100 KB），读完就能背；
--   2) 如果设置是「全部 6 本」，再在空闲时间一片一片把其余册并进来。
--      中途退出也不丢，下次打开接着来；合并没完成照样能背当前册。

LOAD.begin_pool = function(ctx, mode)
  LOAD.mode = mode
  LOAD.last_mode = mode
  LOAD.pool, LOAD.counts = {}, {}
  LOAD.plan = { mode = mode, b = 1 }
  if mode == "ctx" then LOAD.idx = read_json(ctx, "ctx_index.json") else LOAD.idx = nil end
end

-- 用户换了册或板块：把还没并完的活停掉，别拿旧数据盖掉新选择
LOAD.cancel_bg = function()
  LOAD.plan, LOAD.pool, LOAD.counts, LOAD.idx = nil, nil, nil, nil
  LOAD.mode = nil
end

-- 走一步；返回 true 表示六册都装好了
LOAD.advance = function(ctx)
  if not LOAD.plan then return true end
  local plan = LOAD.plan
  local mode, b = plan.mode, plan.b

  if b > NBOOK then
    -- 全部并完，一次性换上合并池，再按合并后的索引重排队列
    if mode == "word" then words, ctxs = LOAD.pool, {} else ctxs, words = LOAD.pool, {} end
    pool_counts = LOAD.counts
    pool_active = true
    loaded_key = "pool"
    POOL.ok = true
    LOAD.plan, LOAD.pool, LOAD.counts, LOAD.idx = nil, nil, nil, nil
    return true
  end

  if not plan.piece then
    local piece
    local ok, err = pcall(function()
      if mode == "word" then
        piece = read_rows(ctx, "words_" .. BOOK_KEY[b] .. ".tsv", COLS.word)
      else
        piece = read_rows(ctx, "contexts_" .. BOOK_KEY[b] .. ".tsv", COLS.ctx)
      end
    end)
    if not ok then
      ctx.log:warn("读第 " .. b .. " 册失败 " .. tostring(err))
      piece = {}
    end
    if type(piece) ~= "table" then piece = {} end
    plan.piece, plan.i = piece, 1
    ctx:after(1, LOAD.bg)
    return false
  end

  local meta = {}
  if mode == "ctx" and type(LOAD.idx) == "table" and type(LOAD.idx.books) == "table" then
    meta = LOAD.idx.books[b] or {}
  end
  local lessons = meta.lessons or {}
  local letters = meta.letters or {}
  local piece = plan.piece
  local pool = LOAD.pool
  local i = plan.i
  local budget_rows = LOAD.slice_rows

  while i <= #piece do
    local it = piece[i]
    if mode == "word" then
      pool[#pool + 1] = {
        book = b, li = i,
        russian = it.russian or "", chinese = it.chinese or "", pos = it.pos or "",
        lesson = it.lesson, usageNotes = it.usageNotes or "",
        formsNote = it.formsNote or "", letter = item_letter(it.russian),
      }
    else
      pool[#pool + 1] = {
        book = b,
        form = it.form or "", sentence = it.sentence or "",
        translation = it.translation or "", trap = it.trap or "",
        zh = it.zh or "", lesson = lessons[i] or 999, letter = letters[i] or "",
      }
    end
    i = i + 1
    budget_rows = budget_rows - 1
    if budget_rows <= 0 then
      plan.i = i
      LOAD.counts[b] = i - 1
      ctx:after(1, LOAD.bg)
      return false
    end
  end

  LOAD.counts[b] = #piece
  plan.piece, plan.i = nil, nil
  plan.b = b + 1
  if ctx.gc then ctx.gc:collect() end
  ctx:after(1, LOAD.bg)
  return false
end

-- 只读当前这一册，读完就能用（启动路径上唯一的读盘）
local function load_one_book(ctx)
  local s = ctx.state
  pool_active = false
  if s.mode == "word" then load_words(ctx, s.book) else load_ctxs(ctx, s.book) end
  load_prog(ctx, s.mode, s.book)
  unk_get(s, s.mode, s.book, (s.mode == "word") and #words or #ctxs)
  if s.mode == "word" then
    local mx = max_lesson()
    s.lf = clamp(s.lf, 1, mx)
    s.lt = clamp(s.lt, 1, mx)
    if s.lf > s.lt then s.lf, s.lt = 1, mx end
  end
  build_queue(ctx)
  s.all_done = (#queue == 0)
end

-- 需要预开的字号：一次只开一个，摊到多个回调里。
-- 真机上首次打开某个字号要从存储卡读字体文件，一页卡片要试十几种字号，
-- 挤在首帧里就会超过 on_draw 时限而被结束。慢慢开、开全了再画，才稳。

local function warm_next(ctx)
  if not LOAD.wi then LOAD.wi = 1 end
  local i = LOAD.wi
  local total = #LOAD.warm_px
  -- 每种字号有两个变体：普通 / 带俄语重音
  local idx = math.floor((i - 1) / 2) + 1
  if idx > total then return true end
  local px = LOAD.warm_px[idx]
  local ac = ((i - 1) % 2 == 1)
  font(px, ac)                 -- 真正的开字体动作：一次只做一个
  LOAD.wi = i + 1
  if LOAD.wi > total * 2 then return true end
  ctx:after(20, LOAD.run)      -- 接着开下一个，不重画
  return false
end

LOAD.run = function(ctx)
  local s = ctx.state
  load_err = nil
  ctx.budget:extend()

  -- 1) 先把字号一个个开好（每次回调只开一个，慢一点但不超时）
  if s.mode ~= "word" and s.mode ~= "ctx" then s.mode = "word" end
  if not LOAD.warmed then
    if not warm_next(ctx) then return end
    LOAD.warmed = true
  end

  -- 2) 读当前一册，读完就能用
  load_one_book(ctx)

  if ST.cold_active and not load_err then
    local cnt = build_cold(ctx, s.mode)
    if cnt == 0 then
      ST.cold_active = false
      s.cold = nil
    end
  end

  LOAD.busy = false
  screen = load_err and "error" or ((#queue > 0) and "card" or "done")
  ST.flipped = false
  ctx:invalidate()

  -- 3) 「全部 6 本」的合并放到能用了以后，一片片后台做
  if s.scope == "all" then
    LOAD.begin_pool(ctx, s.mode)
    ctx:after(1500, LOAD.bg)
  end
end


-- 后台合并：不刷屏、不打断正在背的卡；全部并完才换掉数据并重排
LOAD.bg = function(ctx)
  if not LOAD.plan then return end
  local done = LOAD.advance(ctx)
  if not done then return end
  local s = ctx.state
  -- 并完时再看用户现在是不是还要「全部 6 本」、板块有没有换
  if s.scope ~= "all" or s.mode ~= LOAD.last_mode then
    LOAD.cancel_bg()
    return
  end
  local ok, err = pcall(function()
    build_pool_prog(ctx, s.mode)
    build_queue(ctx)
    s.all_done = (#queue == 0)
  end)
  if not ok then
    ctx.log:warn("并册后重排失败 " .. tostring(err))
    POOL.fallback(ctx)
  end
  if screen == "card" or screen == "done" then ctx:invalidate() end
end


-- 载入中的一页：只画几个字，不让用户以为卡死
-- 注意：屏幕尺寸从 ctx 取，不能用 W/H——它们在文件后面的尺寸表里才声明
local function draw_loading(ctx, g)
  local w = ctx.screen.width
  local h = ctx.screen.height
  local msg = "正在载入词库…"
  if LOAD.busy and not LOAD.plan then
    msg = "正在准备字体…"
  end
  g:text(w // 2, h // 2 - 20, msg, {
    font = font(26), align = "center", valign = "middle",
  })
  g:text(w // 2, h // 2 + 24, "第一次打开需要一会儿", {
    font = font(18), align = "center", valign = "middle",
  })
end


function on_load(ctx)
  ctx_ref = ctx
  fonts = ctx.fonts
  local s = ctx.state
  local v_old = s.v or 0
  s.v = 2
  s.book = clamp(s.book or 1, 1, NBOOK)
  s.mode = (s.mode == "ctx") and "ctx" or "word"
  s.scope = (s.scope == "all") and "all" or "book"
  s.order = (s.order == "alpha" or s.order == "random") and s.order or "lesson"
  local seed = 0
  if ctx.clock.millis then seed = ctx.clock:millis() end
  math.randomseed(seed % 2147483647)
  s.new_at = s.new_at or 1
  s.lf = s.lf or 1
  s.lt = s.lt or 999
  if v_old < 2 then
    -- 旧存档（没有课次范围）默认整册；避免把「第 1 课」当成用户选过的范围
    s.lf, s.lt = 1, 999
  end
  s.unk = (type(s.unk) == "table") and s.unk or {}
  s.goal = clamp(math.floor(tonumber(s.goal) or K.daily_goal), 5, 200)  -- 每日目标张数
  if s.recall == nil then s.recall = true end                       -- 是否混入老词
  if s.front == nil then s.front = "ru" end                         -- 卡片先显示哪一面
  s.new_cap = tonumber(s.new_cap) or 10                              -- 每天最多引入几个新词，0 = 不限
  s.group_cap = tonumber(s.group_cap) or 0                           -- 每组最多几张，0 = 跟随目标
  s.new_n = s.new_n or 0
  s.days_total = s.days_total or 0
  s.streak = s.streak or 0
  if s.total_known == nil then s.total_known = 0 end

  local d = today()
  if type(s.seen) ~= "table" then
    s.seen = {}
    s.seen_n = math.min(s.done or 0, 600)   -- 旧存档：把已经过过的张数当作底数
  else
    -- 更旧的版把「过过的卡」存成表；换成位串，计数保持不变
    for k, v in pairs(s.seen) do
      if type(v) ~= "string" then s.seen[k] = nil end
    end
  end
  if s.day ~= d then
    s.day = d
    s.seen = {}
    s.seen_n = 0
    s.done = 0
    s.known = 0
    s.new_n = 0
  end
  s.seen_n = s.seen_n or 0
  ST.cold_active = s.cold and true or false

  -- 不在 on_load 里读数据，也不马上排队：先让宿主把「载入中」这一帧画出来，
  -- 首帧一出，系统就知道应用活着；读数据的活等第一帧画完再开始。
  screen = "loading"
  LOAD.busy = true
  LOAD.started = false
  LOAD.warmed = false     -- 新会话里字体缓存是空的，要重新逐个开
  LOAD.wi = 1
  LOAD.cancel_bg()      -- 上一轮没并完的活不要带过来

  ST.flipped = false
  -- 单词本记住上次选的册和课次
  WB.book = clamp(tonumber(s.wb_book) or 1, 1, NBOOK)
  WB.lf = clamp(tonumber(s.wb_lf) or 1, 1, 200)
  WB.lt = clamp(tonumber(s.wb_lt) or 999, 1, 200)
  WB.dirty = true
  WB.sel = {}
  if s.wb_sel_book == WB.book and type(s.wb_sel) == "string" and s.wb_sel ~= "" then
    for n in s.wb_sel:gmatch("%d+") do WB.sel[tonumber(n)] = true end
  end
  ST.schedule_minute(ctx)   -- 角落的时间每分钟跟上一次
end

local function next_card(ctx)
  local s = ctx.state
  s.qpos = (s.qpos or 1) + 1
  ST.flipped = false
  if s.qpos > #queue then
    save_prog(ctx, s.mode)

    -- 炒冷饭过完一整本：回到生词本
    if ST.cold_active then
      ST.cold_active = false
      s.cold = nil
      ST.unk_tab = 1
      screen = "unknown"
      ctx:save_state()
      ctx:invalidate()
      return
    end

    -- 还有卡可过就原地续一组，不退出背单词界面
    build_queue(ctx)
    if #queue > 0 then
      s.qpos = 1
      ST.flipped = false
    else
      screen = "done"
    end
  end
  ctx:invalidate()
end

local function prev_card(ctx)
  local s = ctx.state
  if (s.qpos or 1) > 1 then
    s.qpos = s.qpos - 1
    ST.flipped = false
    ctx:invalidate()
  end
end

-- 记录一张卡的结果：写进度（等级 / 到期日 / 难度系数）和不认识标记
local function record_answer(ctx, i, known, mode, book, fuzzy)
  local s = ctx.state
  mode = mode or s.mode
  local list = (mode == "word") and words or ctxs
  local it = list[i]
  if book == nil then
    book = s.book
    if it and it.book then book = it.book end
  end
  local blob = prog[mode] or ""
  local lvl, _, ease = prog_get(blob, i)
  local d = today()
  if lvl <= 0 then
    -- 这张是第一次学：计入「今天引入的新词」，供每天新词上限使用
    if s.new_day ~= d then
      s.new_day = d
      s.new_n = 0
    end
    s.new_n = (s.new_n or 0) + 1
  end
  local nlvl, ndue, nease
  if fuzzy then
    -- 模糊：等级不升不降，稍后再考（2 天后），难度系数下调
    nlvl = clamp(lvl, 1, K.max_lvl)
    nease = clamp(ease - 1, EASE_MIN, EASE_MAX)
    ndue = d + 2
  elseif known then
    if lvl <= 0 then
      -- 新词第一次通过：今天之内还要再见一次（学习步骤 1）
      nlvl, nease, ndue = 1, ease, d
    elseif lvl == 1 then
      -- 第二次通过：明天再来（学习步骤 2），难度系数上调
      nlvl, nease, ndue = 2, clamp(ease + 1, EASE_MIN, EASE_MAX), d + 1
    else
      -- 已毕业的卡：等级 +1，间隔 = 基准表 × ease / 2.5
      nlvl = clamp(lvl + 1, 1, K.max_lvl)
      nease = clamp(ease + 2, EASE_MIN, EASE_MAX)
      local days = interval_days(nlvl, nease)
      -- 抖动 ±10%：同一天学会的一批词不会永远挤在同一天到期
      if days >= 3 then
        local j = math.floor(days * 0.1 + 0.5)
        if j > 0 then days = days + math.random(-j, j) end
        if days < 1 then days = 1 end
      end
      ndue = d + days
    end
  else
    -- 不认识：退回学习步骤 1，难度系数下调，当天还要再见
    nlvl = 1
    nease = clamp(ease - 3, EASE_MIN, EASE_MAX)
    ndue = d
  end
  prog[mode] = prog_set(blob, i, nlvl, ndue, nease)
  local flag = (known and not fuzzy) and "0" or "1"

  -- 先看原来是不是「不熟」：原来不熟、这回答对 → 进「已巩固」
  local was_unk
  if pool_active and mode == s.mode then
    was_unk = ((unk_pool or ""):sub(i, i) == "1")
    local v = unk_pool or ""
    unk_pool = v:sub(1, i - 1) .. flag .. v:sub(i + 1)
    pool_dirty[book] = true
  else
    was_unk = (unk_get(s, mode, book, (mode == "word") and #words or #ctxs):sub(i, i) == "1")
    unk_set(s, mode, book, i, flag)
  end
  if flag == "1" then
    set_fixed(ctx, mode, book, i, "0")
  elseif was_unk then
    set_fixed(ctx, mode, book, i, "1")
  end
end

-- 答错时把这张卡插回本组稍后再练（最多 K.requeue_max 次）
local function requeue(ctx, i)
  local n = requeued[i] or 0
  if n >= K.requeue_max then return end
  requeued[i] = n + 1
  local pos = math.min(#queue + 1, (ctx.state.qpos or 1) + 1 + K.requeue_gap)
  table.insert(queue, pos, i)
  ctx.state.qlen = #queue
end

local function answer(ctx, known, fuzzy)
  local s = ctx.state
  local i = queue[s.qpos]
  if not i then return end
  record_answer(ctx, i, known, nil, nil, fuzzy)

  local first = mark_seen(ctx, s.mode, i)
  if known and first then s.known = (s.known or 0) + 1 end
  s.dirty = (s.dirty or 0) + 1

  if not known or fuzzy then
    requeue(ctx, i)
  else
    -- 新卡刚学会：本组里再来一次，当天就过两遍
    local lvl = prog_get(prog[s.mode] or "", i)
    if lvl == 1 then requeue(ctx, i) end
  end

  mark_goal(ctx)
  if s.dirty >= 8 then
    save_prog(ctx, s.mode)
    ctx:save_state()
    s.dirty = 0
  end
  next_card(ctx)
end

-- 三个板块各进各自的设置页；只切数据，不直接进卡片
local function enter_settings(ctx, mode)
  local s = ctx.state
  LOAD.cancel_bg()
  ST.set_page = 1
  focus_g, focus_i = 1, 1
  screen = "menu"
  if s.mode ~= mode then
    save_prog(ctx, s.mode)
    pool_active = false
    s.mode = mode
    s.new_at = 1
    -- 换板块要重读词库：六册合并很耗时，交给载入器单独一次回调做，
    -- 否则在按键回调里（只有 1000 ms）一超时就闪退
    if s.scope == "all" then
      LOAD.busy = true
      screen = "loading"
      ctx:after(1, LOAD.run)
      return
    end
    if mode == "word" then load_words(ctx, s.book) else load_ctxs(ctx, s.book) end
    load_prog(ctx, mode, s.book)
    unk_get(s, mode, s.book, (mode == "word") and #words or #ctxs)
    if mode == "word" then
      local mx = max_lesson()
      s.lf = clamp(s.lf or 1, 1, mx)
      s.lt = clamp(s.lt or mx, 1, mx)
      if s.lf > s.lt then s.lf, s.lt = 1, mx end
    end
    queue = {}
    s.qpos = 1
    s.qlen = 0
    s.all_done = false
  end
  ctx:invalidate()
end

local function switch_book(ctx, bi)
  local s = ctx.state
  LOAD.cancel_bg()
  save_prog(ctx, s.mode)
  pool_active = false
  s.book = bi
  s.scope = "book"
  s.new_at = 1
  if s.mode == "word" then load_words(ctx, bi) else load_ctxs(ctx, bi) end
  load_prog(ctx, s.mode, bi)
  unk_get(s, s.mode, bi, (s.mode == "word") and #words or #ctxs)
  if s.mode == "word" then
    s.lf, s.lt = 1, max_lesson()
  else
    s.lf, s.lt = 1, 1
  end
  build_queue(ctx)
  screen = load_err and "error" or ((#queue > 0) and "card" or "done")
  ST.flipped = false
  ctx:invalidate()
end

function on_leave(ctx)
  wb_end_edit()
  local s = ctx.state
  if s.mode then save_prog(ctx, s.mode) end
end

-- ------------------------------------------------------------------
-- 绘制
-- ------------------------------------------------------------------

local W, H = 480, 800
local CX, CW = 16, 448          -- 内容区左缘 / 宽度，每帧按屏幕算
local BTN = {}                  -- 本帧的点按热区
local PICKW, pick_seq = {}, 0   -- 本帧例句里可长按的词：热区 id → 词的原样写法
-- 前向声明：卡片绘制在这两个函数之前，先留名字，正文在后面赋值
local layout_words, draw_ru_line
local NAV = {}                  -- 无触摸设备的分组焦点：{{id,...},...}
local focus_g, focus_i = 1, 1
local POINTER = true            -- 本帧是否有触摸屏
local draw_key = nil

-- 尺寸表：应用里所有长度只从这张表和字体行高来
local S = {
  header_h = 64, unk_page = 8, card_r = 18, in_r = 12, pages = 3, line_pad = 3,
  status_px = 16, mark = "皓天科技",
  xs = 4, sm = 8, md = 16, lg = 24, xl = 40,
  margin = 16, radius = 8, radius_lg = 16,
  line = 2, line_bold = 3, hit = 44, bar = 6,
  sample = "中Ж0", sample_ac = "中Ж0" .. ACCENT,
  key_label = { back = "返回", ok = "确定", left = "左", right = "右", up = "上", down = "下" },
}

-- 字号阶梯：整个应用共用这几组，避免开出太多字号组合

-- 每类文字的可选字号阶梯，跟 pick_font / pick_line 一起用
local L = {
  big = { 52, 44, 36, 30, 26, 22 },
  title = { 30, 26, 22, 20 },
  body = { 24, 22, 20 },
  small = { 20, 18, 16 },
  mini = { 18, 16 },
  action = { 30, 26, 20 },
}

-- 全局字阶：设置页里的字号只从这一套里取，保证大小比例统一
local TX = { tab = 22, chip = 18, row = 20, sec = 18, head = 20, note = 16 }

font = function(px, accent)
  px = math.floor(px or 24)
  if px < 8 then px = 8 elseif px > 96 then px = 96 end
  local k = accent and (px .. "a") or tostring(px)
  local f = F[k]
  if f then return f end
  -- 预热还没走完时不在这里开新字号：真机上这一步要读存储卡，
  -- 放在 on_draw 里会把一帧拖过时限。先拿已开好的替代，预热完自然就有了。
  if LOAD and LOAD.busy and not LOAD.warmed then
    local alt = F[tostring(px)] or F[px .. "a"]
    if alt then return alt end
    if F.__fallback then return F.__fallback end
    if fonts then
      local base = fonts.medium
      F.__fallback = base
      return base
    end
  end
  local sample = accent and S.sample_ac or S.sample
  if fonts and fonts.size then f = fonts:size(px, sample) end
  if not f then f = fonts.medium end
  F[k] = f
  return f
end

local function has_accent(text)
  return text ~= nil and text:find(ACCENT, 1, true) ~= nil
end

-- layout 的第三个返回值是「排下了多少字节」，所以这里用字节数比较
local function need_bytes(text)
  local n = #text
  if n < 1 then n = 1 end
  return n
end

-- 在字号阶梯里挑第一个能把整段文字完整放进矩形的字体
local function pick_font(text, w, h, ladder, gap)
  text = text or ""
  local ac = has_accent(text)
  local need = need_bytes(text)
  for i = 1, #ladder do
    local f = font(ladder[i], ac)
    local _, _, used = f:layout(text, w, h, { wrap = "word", line_gap = gap or 0 })
    if used and used >= need then return f end
  end
  return font(ladder[#ladder], ac)
end

-- 单行文字：挑第一个宽度放得下的字号
local function pick_line(text, maxw, ladder)
  text = text or ""
  local ac = has_accent(text)
  for i = 1, #ladder do
    local f = font(ladder[i], ac)
    if f:measure(text) <= maxw then return f end
  end
  return font(ladder[#ladder], ac)
end

-- 按字节切 UTF-8 时不切坏字：返回每个字符边界之后的字节位置
local function utf8_bounds(text)
  local b = { 0 }
  local i = 1
  while i <= #text do
    local c = text:byte(i)
    local len = 1
    if c >= 240 then len = 4 elseif c >= 224 then len = 3 elseif c >= 192 then len = 2 end
    i = i + len
    b[#b + 1] = i - 1
  end
  return b
end

-- 单行文字：放不下就截断加省略号，绝不让相邻两栏互相压住
local function fit_text(f, text, maxw)
  text = text or ""
  if maxw <= 0 then return "" end
  local full = f:measure(text)
  if full == nil or full <= maxw then return text end
  local b = utf8_bounds(text)
  local low, high = 1, #b - 1
  local best = 0
  while low <= high do
    local mid = (low + high) // 2
    local sub = text:sub(1, b[mid + 1] or 0) .. "…"
    local mw = f:measure(sub)
    if mw ~= nil and mw <= maxw then best = mid; low = mid + 1 else high = mid - 1 end
  end
  if best <= 0 then return "…" end
  return text:sub(1, b[best + 1]) .. "…"
end

local function bottom_y()
  return POINTER and (H - S.lg) or (H - 68)
end

local function scope_label()
  local s = ctx_ref.state
  if s.scope == "all" then return "全部 6 本" end
  return BOOK_NAME[s.book]
end

local function meta_line(item)
  local parts = {}
  if type(item.book) == "number" then
    parts[#parts + 1] = BOOK_NAME[item.book]
  end
  if item.pos and item.pos ~= "" then parts[#parts + 1] = item.pos end
  if item.lesson then
    parts[#parts + 1] = "第 " .. tostring(math.floor(item.lesson)) .. " 课"
  end
  return table.concat(parts, " · ")
end

-- ------------------------------------------------------------------
-- 基础件
-- ------------------------------------------------------------------

local function register(id, x, y, w, h)
  if id then BTN[#BTN + 1] = { id = id, x = x, y = y, w = w, h = h } end
end

local function nav(...)
  NAV[#NAV + 1] = { ... }
end

local function is_focused(id)
  if POINTER then return false end
  local grp = NAV[focus_g]
  return grp ~= nil and grp[focus_i] == id
end

local function focus_ring(g, x, y, w, h)
  g:rect(x - 4, y - 4, w + 8, h + 8, { radius = S.radius + 2, line_width = S.line_bold })
end

local function hit(x, y)
  for k = #BTN, 1, -1 do
    local b = BTN[k]
    if x >= b.x and x < b.x + b.w and y >= b.y and y < b.y + b.h then
      return b.id
    end
  end
  return nil
end

local function progress_bar(g, x, y, w, frac)
  local h = S.bar
  g:rect(x, y, w, h, { radius = 3, line_width = 1 })
  local fw = math.floor(w * clamp(frac, 0, 1))
  if fw > 4 then
    g:rect(x, y, fw, h, { fill = true, radius = 3 })
  end
end

local function section_label(g, x, y, w, text)
  local f = font(TX.sec)
  g:rect(x, y + 7, 4, 13, { fill = true })
  g:text(x + 11, y + 13, text, { font = f, valign = "middle" })
  local tw = f:measure(text)
  if tw + 34 < w then
    g:rect(x + tw + 24, y + 13, w - tw - 24, 1, { fill = true })
  end
  return y + 26
end

-- 分段按钮：选中时黑底白字
local function chip(g, id, x, y, w, h, label, on)
  register(id, x, y, w, h)
  local f = font(TX.chip)
  if f:measure(label) > w - 2 * S.sm then f = font(TX.sec) end
  if on then
    g:rect(x, y, w, h, { fill = true, radius = S.radius })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle", color = 0 })
  else
    g:rect(x, y, w, h, { radius = S.radius, line_width = S.line })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle" })
  end
  if is_focused(id) then focus_ring(g, x, y, w, h) end
end

-- 主操作 / 次操作按钮
local function action(g, id, x, y, w, h, label, filled)
  register(id, x, y, w, h)
  local f = pick_line(label, w - 2 * S.md, L.action)
  if filled then
    g:rect(x, y, w, h, { fill = true, radius = S.radius_lg })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle", color = 0 })
  else
    g:rect(x, y, w, h, { radius = S.radius_lg, line_width = S.line_bold })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle" })
  end
  if is_focused(id) then focus_ring(g, x, y, w, h) end
end

-- 整行的设置项：左边标签，右边值 + 箭头
local function row_button(g, id, x, y, w, h, label, value, no_arrow)
  register(id, x, y, w, h)
  g:rect(x, y, w, h, { radius = S.radius, line_width = S.line })
  local lf = font(TX.row)
  g:text(x + S.md, y + h // 2, label, { font = lf, valign = "middle" })
  local cx = x + w - S.md
  if not no_arrow then
    local cy = y + h // 2
    g:polyline({ cx - 6, cy - 6, cx, cy, cx - 6, cy + 6 }, { line_width = S.line })
    cx = cx - 14
  end
  if value and value ~= "" then
    local room = w - 2 * S.md - lf:measure(label) - 24
    if room < 40 then room = 40 end
    g:text(cx, y + h // 2, value, {
      font = pick_line(value, room, L.small), align = "right", valign = "middle",
    })
  end
  if is_focused(id) then focus_ring(g, x, y, w, h) end
end

local function tab(g, id, x, y, w, label, on)
  register(id, x, y, w, S.hit)
  local f = font(TX.tab)
  -- 选中的板块：实心黑底白字 + 细白边，未选中只留描边，一眼看出在哪一块
  local h = 42
  if on then
    g:rect(x, y, w, h, { radius = S.radius_lg, fill = true })
    g:rect(x + 3, y + 3, w - 6, h - 6, { radius = S.radius, line_width = 1, color = 0 })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle", color = 0 })
  else
    g:rect(x, y, w, h, { radius = S.radius_lg, line_width = S.line })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle" })
  end
  if is_focused(id) then focus_ring(g, x, y, w, h) end
end

-- 顶栏：标题 + 右侧图标按钮（菜单三横线 / 返回箭头）
local function draw_header(g, title, icon_id, kind, right_text)
  local icon_w = icon_id and 52 or 0
  local rf, right_w = nil, 0
  if right_text and right_text ~= "" then
    rf = font(18)
    right_w = rf:measure(right_text) + 16
  end
  local max_w = W - S.margin - icon_w - right_w - CX - 8
  if max_w < 96 then max_w = 96 end
  local tf = pick_line(title, max_w, L.title)
  g:text(CX, S.header_h // 2, title, { font = tf, valign = "middle" })
  if rf then
    g:text(W - S.margin - icon_w, S.header_h // 2, right_text,
      { font = rf, align = "right", valign = "middle" })
  end
  if icon_id then
    local b = 40
    local bx, by = W - S.margin - b, (S.header_h - b) // 2
    register(icon_id, bx - 6, by - 6, b + 12, b + 12)
    g:rect(bx, by, b, b, { radius = S.radius, line_width = S.line })
    if kind == "back" then
      g:polyline({ bx + 24, by + 11, bx + 15, by + 20, bx + 24, by + 29 },
        { line_width = S.line_bold })
      g:rect(bx + 14, by + 19, 14, 2, { fill = true })
    else
      for i = 0, 2 do
        g:rect(bx + 11, by + 13 + i * 6, 18, 2, { fill = true })
      end
    end
    if is_focused(icon_id) then focus_ring(g, bx, by, b, b) end
  end
  g:rect(0, S.header_h, W, S.line, { fill = true })
end

-- 分段说明：先量出每段真正要几行，再按可用高度分配，最后一块也能读完整
local function draw_sections(g, x, w, y0, y1, sections)
  local items = {}
  for i = 1, #sections do
    local t = sections[i].text
    if t and t ~= "" then
      items[#items + 1] = { label = sections[i].label, text = t }
    end
  end
  if #items == 0 then return end

  local avail = w - 4
  -- 第一遍：按统一字号量出每段要几行（最多 8 行）
  local lh = font(TX.row).line_height
  for i = 1, #items do
    local it = items[i]
    it.font = pick_font(it.text, avail, 400, L.body, 2)
    lh = it.font.line_height
    local total = #it.text
    it.need = 8
    for n = 1, 8 do
      local _, _, used = it.font:layout(it.text, avail, n * lh, { line_gap = 2 })
      if used and used >= total then it.need = n; break end
    end
  end

  -- 可用多少行：扣掉每段的标题行和段间距
  local gap = S.lg
  local room = y1 - y0 - #items * 26 - (#items - 1) * gap
  local want = 0
  for i = 1, #items do want = want + items[i].need end
  local can = math.max(#items, room // lh)
  -- 超了就一点一点削最长的那段，保证每段至少留两行
  while want > can do
    local bi, bn = nil, 0
    for i = 1, #items do
      if items[i].need > bn and items[i].need > 2 then bi, bn = i, items[i].need end
    end
    if not bi then break end
    items[bi].need = items[bi].need - 1
    want = want - 1
  end

  local y = y0
  for i = 1, #items do
    local it = items[i]
    local h = 26 + it.need * lh
    if y + h > y1 then h = math.max(44, y1 - y) end
    g:rect(x, y + 7, 6, 6, { fill = true })
    g:text(x + 14, y + 10, it.label, { font = font(18), valign = "middle" })
    g:text_box(x, y + 26, avail, h - 26, it.text, {
      font = it.font, wrap = "word", line_gap = 2, overflow = "ellipsis",
    })
    y = y + h + gap
  end
end

local function stat_cell(g, x, y, w, h, value, label)
  g:rect(x, y, w, h, { radius = S.radius, line_width = S.line })
  g:text(x + w // 2, y + h // 2 - 10, value, {
    font = pick_line(value, w - 2 * S.md, { 30, 26, 22 }), align = "center", valign = "middle",
  })
  g:text(x + w // 2, y + h - 18, label, {
    font = font(TX.note), align = "center", valign = "middle",
  })
end

-- 当前范围里已学 / 共多少张
local function scope_progress(mode)
  local blob = prog[mode] or ""
  local n = (mode == "word") and #words or #ctxs
  local total, learned = 0, 0
  for i = 1, n do
    if lesson_ok(i) then
      total = total + 1
      if prog_get(blob, i) > 0 then learned = learned + 1 end
    end
  end
  return learned, total
end

local function empty_state(g, msg)
  local cx, cy = W // 2, 300
  g:circle(cx, cy, 34, { line_width = S.line })
  g:rect(cx - 12, cy - 1, 24, 2, { fill = true })
  g:text_box(cx - CW // 2, cy + 56, CW, 90, msg, {
    font = pick_font(msg, CW, 90, L.body, 4), align = "center", wrap = "word", line_gap = 4,
  })
end

-- ------------------------------------------------------------------
-- 卡片
-- ------------------------------------------------------------------

-- 卡片：投影 + 双层圆角框 + 左上角小标签，做出一点厚度和层次

-- 卡片相关的小绘制函数收进一张表，少占顶层局部变量
local CR = {}

CR.card_frame = function(g, x, y, w, h)
  g:rect(x + 5, y + 6, w, h, { radius = S.card_r, line_width = 2 })
  g:rect(x, y, w, h, { radius = S.card_r, line_width = S.line_bold })
  g:rect(x + 5, y + 5, w - 10, h - 10, { radius = S.card_r - 4, line_width = 1 })
end

-- 目标达成的小提示：卡片顶部一块黑底白字，几秒后自己收起
local function flash_banner(g, msg)
  -- 卡片顶部那条框线上，正好顶替原来的小标签位置
  local x, y = CX, S.header_h + 36
  local f = pick_line(msg, CW - 70, { 18, 16 })
  local tw = math.min(f:measure(msg) + 26, CW - 44)
  local h = 32
  g:rect(x + 24, y - 13, tw, h, { radius = h // 2, fill = true })
  g:text(x + 24 + tw // 2, y - 13 + h // 2, msg, {
    font = f, align = "center", valign = "middle", color = 0,
  })
end

-- 卡片上的小标签，压在框线上
CR.card_tag = function(g, x, y, text)
  if not text or text == "" then return end
  if goal_flash then return end
  local f = font(16)
  local tw = f:measure(text) + 26
  g:rect(x + 22, y - 15, tw, 30, { radius = 15, fill = true })
  g:text(x + 22 + tw // 2, y, text, {
    font = f, align = "center", valign = "middle", color = 0,
  })
end

-- 卡里的小卡：描边 + 轻微投影，和外面的大卡分层
CR.inner_card = function(g, x, y, w, h)
  g:rect(x + 3, y + 4, w, h, { radius = S.in_r, line_width = 1 })
  g:rect(x, y, w, h, { radius = S.in_r, line_width = S.line })
end

CR.inner_card_label = function(g, x, y, text)
  g:text(x + 16, y + 18, text, { font = font(16), valign = "middle" })
end

-- 大卡占的矩形：顶栏（含进度条）之下、按钮之上
CR.card_box = function()
  local top = S.header_h + 36
  local btn_top = bottom_y() - 84
  return CX, top, CW, (btn_top - S.md) - top
end

-- 三档判定：忘了 / 模糊 / 认识。中间这一档对应「勉强想起」
CR.card_buttons = function(g, pref)
  pref = pref or ""
  local by = bottom_y() - 84
  local gap = 10
  local bw = (CW - 2 * gap) // 3
  action(g, pref .. "unknown", CX, by, bw, 72, "忘了", false)
  action(g, pref .. "fuzzy", CX + bw + gap, by, bw, 72, "模糊", false)
  action(g, pref .. "known", CX + 2 * (bw + gap), by, bw, 72, "认识", true)
end

CR.card_tag_text = function(item, fallback)
  if type(item.book) == "number" then return BOOK_NAME[item.book] end
  return fallback
end

-- 小徽标：词性 / 课次 / 册名这类短信息
CR.badge = function(g, x, y, text, filled)
  local f = font(16)
  local w = f:measure(text) + 24
  if filled then
    g:rect(x, y, w, 28, { radius = 14, fill = true })
    g:text(x + w // 2, y + 14, text, {
      font = f, align = "center", valign = "middle", color = 0,
    })
  else
    g:rect(x, y, w, 28, { radius = 14, line_width = 1 })
    g:text(x + w // 2, y + 14, text, { font = f, align = "center", valign = "middle" })
  end
  return w
end

CR.card_front_word = function(g, item, pref)
  local s = ctx_ref.state
  local zh_first = (s.front == "zh")
  local x, y, w, h = CR.card_box()
  CR.card_frame(g, x, y, w, h)
  CR.card_tag(g, x, y, CR.card_tag_text(item, zh_first and "看中文想俄语" or "俄语单词"))

  -- 主角放一块居中的内卡里，大小跟着文字走，不在卡里留一大片空白
  local iw = w - 48
  local tw = math.min(iw, 340)
  local tx = x + (w - tw) // 2
  local th = clamp(h * 52 // 100, 200, 340)
  local group = th + S.md + 28
  local area_top, area_bot = y + 30, y + h - 76
  local ty = area_top + math.max(0, (area_bot - area_top - group) // 2)

  CR.inner_card(g, tx, ty, tw, th)
  g:text(tx + 16, ty + 18, zh_first and "中文" or "俄语", { font = font(16), valign = "middle" })

  if zh_first then
    -- 先看中文时只给中文和词性，用法、变格这些都不露
    local zh = item.chinese or ""
    g:text_box(tx + 12, ty + 32, tw - 24, th - 44, zh, {
      font = pick_font(zh, tw - 40, th - 44, { 44, 36, 30, 26, 22, 20 }, 4),
      align = "center", valign = "middle", wrap = "word", line_gap = 4,
    })
  else
    local hw = headword(item.russian)
    g:text_box(tx + 12, ty + 32, tw - 24, th - 44, hw, {
      font = pick_font(hw, tw - 40, th - 44, L.big, 4),
      align = "center", valign = "middle", wrap = "word", line_gap = 4,
    })
  end

  -- 内卡下面：小徽标，居中排
  local badges = {}
  if zh_first then
    -- 只给词性，别的一概不提示
    if item.pos and item.pos ~= "" then badges[#badges + 1] = item.pos end
  else
    if type(item.book) == "number" then
      badges[#badges + 1] = BOOK_NAME[item.book]
    end
    if item.pos and item.pos ~= "" then badges[#badges + 1] = item.pos end
    if item.lesson then
      badges[#badges + 1] = "第 " .. tostring(math.floor(item.lesson)) .. " 课"
    end
  end
  if #badges > 0 then
    local widths, total = {}, 0
    for i = 1, #badges do
      local f = font(16)
      widths[i] = f:measure(badges[i]) + 24
      total = total + widths[i]
    end
    total = total + (S.sm * (#badges - 1))
    local bx = x + (w - total) // 2
    local byy = ty + th + S.md
    for i = 1, #badges do
      CR.badge(g, bx, byy, badges[i], i == 1)
      bx = bx + widths[i] + S.sm
    end
  end

  -- 底部只留一句操作提示
  local hint
  if zh_first then
    hint = POINTER and "点按卡片看俄语" or "确定键看俄语"
  else
    hint = POINTER and "点按卡片看释义" or "确定键看释义"
  end
  local hy = y + h - 36
  g:text(x + w // 2, hy, hint, {
    font = pick_line(hint, iw, L.mini), align = "center", valign = "middle",
  })

  CR.card_buttons(g, pref)
end

CR.card_back_word = function(g, item, pref)
  local s = ctx_ref.state
  local zh_first = (s.front == "zh")
  local x, y, w, h = CR.card_box()
  CR.card_frame(g, x, y, w, h)
  CR.card_tag(g, x, y, CR.card_tag_text(item, "释义"))

  local ix, iw = x + 24, w - 48
  local by = bottom_y() - 84
  local bottom = y + h - 18

  local meta = meta_line(item)
  local has_note = (item.usageNotes or "") ~= "" or (item.formsNote or "") ~= ""
  local gap = S.md
  local meta_h = (meta ~= "") and 24 or 0
  local note_h = has_note and 132 or 0
  local room = bottom - (y + 28) - meta_h - note_h - gap * (has_note and 3 or 2)
  if room < 160 then room = 160 end
  -- 先看中文时俄语是答案，给更大的一块
  local ah = zh_first and (room * 42 // 100) or (room * 34 // 100)
  local ch = room - ah

  local ay = y + 28
  CR.inner_card(g, ix, ay, iw, ah)
  CR.inner_card_label(g, ix, ay, "俄语")
  local russian = item.russian or ""
  g:text_box(ix + 12, ay + 32, iw - 24, ah - 42, russian, {
    font = pick_font(russian, iw - 34, ah - 42, { 40, 34, 30, 26, 24, 22, 20 }, 2),
    align = "center", valign = "middle", wrap = "word", line_gap = 2, overflow = "ellipsis",
  })

  local cy = ay + ah + gap
  CR.inner_card(g, ix, cy, iw, ch)
  CR.inner_card_label(g, ix, cy, "中文")
  local chinese = item.chinese or ""
  g:text_box(ix + 12, cy + 32, iw - 24, ch - 42, chinese, {
    font = pick_font(chinese, iw - 34, ch - 42,
      zh_first and { 30, 26, 22, 20 } or { 40, 34, 30, 26, 22, 20 }, 3),
    align = "center", valign = "middle", wrap = "word", line_gap = 3, overflow = "ellipsis",
  })

  local sy = cy + ch
  if meta ~= "" then
    g:text(x + w // 2, sy + 14, meta, {
      font = pick_line(meta, iw, L.mini), align = "center", valign = "middle",
    })
    sy = sy + meta_h
  end
  draw_sections(g, ix, iw, sy + gap, by - 20, {
    { label = "用法", text = item.usageNotes },
    { label = "变格 / 变位", text = item.formsNote },
  })

  CR.card_buttons(g, pref)
end

CR.card_front_ctx = function(g, item, pref)
  local x, y, w, h = CR.card_box()
  CR.card_frame(g, x, y, w, h)
  CR.card_tag(g, x, y, CR.card_tag_text(item, "语境卡"))

  local ix, iw = x + 24, w - 48
  local iy = y + 28

  -- 两张内卡吃掉卡片高度，中间只留一道分隔
  local hint = POINTER and "点按卡片看答案" or "确定键看答案"
  local room = h - 28 - 62
  local ih = room * 60 // 100
  local zh_h = room - ih - S.md

  CR.inner_card(g, ix, iy, iw, ih)
  CR.inner_card_label(g, ix, iy, "补全句子")
  local sentence = blanked(item.sentence, item.form, item.hw)
  local sf = pick_font(sentence, iw - 30, ih - 46, { 30, 28, 26, 24, 22, 20 }, 8)
  draw_ru_line(g, ix + 10, iy + 34, iw - 20, ih - 46, sentence, sf, nil, 8)

  local ty = iy + ih + S.md
  CR.inner_card(g, ix, ty, iw, zh_h)
  CR.inner_card_label(g, ix, ty, "中文")
  local tr = item.translation or ""
  g:text_box(ix + 10, ty + 32, iw - 20, zh_h - 42, tr, {
    font = pick_font(tr, iw - 30, zh_h - 42, L.body, 3),
    wrap = "word", line_gap = 3, overflow = "ellipsis",
  })

  g:text(x + w // 2, y + h - 30, hint, {
    font = pick_line(hint, iw, L.mini), align = "center", valign = "middle",
  })

  CR.card_buttons(g, pref)
end

CR.card_back_ctx = function(g, item, pref)
  local x, y, w, h = CR.card_box()
  CR.card_frame(g, x, y, w, h)
  CR.card_tag(g, x, y, CR.card_tag_text(item, "语境卡"))

  local ix, iw = x + 24, w - 48
  local by = bottom_y() - 84
  local bottom = y + h - 18
  local gap = S.md

  local trap = item.trap or ""
  local trap_h = (trap ~= "") and math.max(96, (bottom - y - 28) * 32 // 100) or 0
  local room = bottom - (y + 28) - trap_h - gap * ((trap ~= "") and 2 or 1)
  if room < 180 then room = 180 end
  local ah = room * 46 // 100
  local ch = room - ah

  -- 原句
  local ay = y + 28
  CR.inner_card(g, ix, ay, iw, ah)
  CR.inner_card_label(g, ix, ay, "原句")
  local sentence = item.sentence or ""
  local sf = pick_font(sentence, iw - 30, ah - 42, { 26, 24, 22, 20 }, 6)
  draw_ru_line(g, ix + 10, ay + 32, iw - 20, ah - 42, sentence, sf,
    ST.pick_word, 6)

  -- 答案：俄语词形 + 中文
  local cy = ay + ah + gap
  CR.inner_card(g, ix, cy, iw, ch)
  CR.inner_card_label(g, ix, cy, "答案")
  local form = item.form or ""
  g:text_box(ix + 10, cy + 32, iw - 20, 48, form, {
    font = pick_font(form, iw - 30, 48, { 32, 28, 26, 24, 22, 20 }, 1),
    valign = "middle", wrap = "word", overflow = "ellipsis",
  })
  local zh = item.zh or ""
  local zy = cy + 84
  g:text_box(ix + 10, zy, iw - 20, cy + ch - zy - 10, zh, {
    font = pick_font(zh, iw - 30, cy + ch - zy - 10, L.body, 2),
    wrap = "word", line_gap = 2, overflow = "ellipsis",
  })

  draw_sections(g, ix, iw, cy + ch + gap, by - 20, {
    { label = "易错点", text = trap },
  })

  CR.card_buttons(g, pref)
end

CR.draw_card = function(g)
  local s = ctx_ref.state
  local total = math.max(1, #queue)
  local pos = clamp(s.qpos or 1, 1, total)
  local title = ST.cold_active and "炒冷饭" or scope_label()
  draw_header(g, title, "menu", "menu", pos .. " / " .. total)
  progress_bar(g, CX, S.header_h + 12, CW, pos / total)
  nav("menu")

  local i = queue[pos]
  if not i then return end
  if s.mode == "word" then
    local item = words[i]
    if not item then return end
    if ST.flipped then CR.card_back_word(g, item) else CR.card_front_word(g, item) end
  else
    local item = ctxs[i]
    if not item then return end
    if ST.flipped then CR.card_back_ctx(g, item) else CR.card_front_ctx(g, item) end
  end
  if ST.flipped then nav("unknown", "fuzzy", "known") end
  if goal_flash then flash_banner(g, flash_msg) end
end

-- ------------------------------------------------------------------
-- 设置 / 选册
-- ------------------------------------------------------------------

-- ------------------------------------------------------------------
-- 设置：单词卡 / 语境卡各自一页设置，内部分页
-- ------------------------------------------------------------------


-- 底部状态行：时间靠左、页码圆点居中、水印靠右，排在同一行
local function status_y()
  if POINTER then return H - 18 end
  return H - 84
end

-- 页脚：继续复习按钮 + 页码圆点（圆点与底部的时间、水印同一行）
local function settings_footer(g, label)
  local by = status_y() - 96
  action(g, "start", CX, by, CW, 64, label, true)
  nav("start")

  local n = S.pages
  local gap = 22
  local total = (n - 1) * gap
  local dx = CX + CW // 2 - total // 2
  local dy = status_y()
  for i = 1, n do
    local cxp = dx + (i - 1) * gap
    register("page_" .. i, cxp - 14, dy - 14, 28, 28)
    if i == ST.set_page then
      g:circle(cxp, dy, 5, { fill = true })
    else
      g:circle(cxp, dy, 5, { line_width = 2 })
    end
  end

  -- 没有触摸时，在圆点上方一行极小的字提示翻页
  if not POINTER then
    g:text(CX + CW // 2, dy - 22, "上下键翻页", {
      font = font(16), align = "center", valign = "middle",
    })
  end

  -- 本页的可选项收成一条：左右键在本页内移动，上下键留给翻页；
  -- 板块页签与角落的反馈不进焦点，键盘不会跨板块跳走
  local skip = {}
  if POINTER then
    -- 有触摸时板块与反馈用点按，键盘只在当前页的设置项之间走
    skip = { mode_word = true, mode_ctx = true, unknown_list = true, feedback = true }
  end
  local flat = {}
  for i = 1, #NAV do
    local grp = NAV[i]
    for k = 1, #grp do
      if not skip[grp[k]] then flat[#flat + 1] = grp[k] end
    end
  end
  NAV = { flat }
end

local function page_head(g, text)
  local f = font(TX.head)
  local y = S.header_h + 66
  g:rect(CX, y, 3, 12, { fill = true })
  g:text(CX + 10, y + 10, text, { font = f, valign = "middle" })
  return y + 22
end

-- 第 1 页：复习范围（册 / 排序 / 课次）
local function settings_scope(g, s, is_word)
  local y = page_head(g, "复习范围")
  local half = (CW - S.md) // 2
  chip(g, "scope_book", CX, y, half, 44, "当前册", s.scope == "book")
  chip(g, "scope_all", CX + half + S.md, y, half, 44, "全部 6 本", s.scope == "all")
  nav("scope_book", "scope_all")
  y = y + 44 + S.md

  if s.scope == "all" then
    y = section_label(g, CX, y, CW, "排序")
    local w3 = (CW - 2 * S.sm) // 3
    local cur = is_word and (s.order or "lesson") or (s.ctx_order or "lesson")
    chip(g, "order_lesson", CX, y, w3, 44, "课次", cur == "lesson")
    chip(g, "order_alpha", CX + w3 + S.sm, y, w3, 44, "字母", cur == "alpha")
    chip(g, "order_random", CX + 2 * (w3 + S.sm), y, w3, 44, "随机", cur == "random")
    nav("order_lesson", "order_alpha", "order_random")
    y = y + 44 + S.md
  end

  y = section_label(g, CX, y, CW, "选择册")
  local bw = (CW - 2 * S.sm) // 3
  for bi = 1, NBOOK do
    local col = (bi - 1) % 3
    local row = (bi - 1) // 3
    chip(g, "book_" .. bi, CX + col * (bw + S.sm), y + row * (48 + S.sm), bw, 48,
      BOOK_NAME[bi], s.scope == "book" and bi == s.book)
  end
  nav("book_1", "book_2", "book_3")
  nav("book_4", "book_5", "book_6")
  y = y + 2 * 48 + S.sm + S.md

  if s.scope == "book" and is_word then
    local mx = max_lesson()
    local lf, lt = s.lf or 1, s.lt or mx
    local val = (lf <= 1 and lt >= mx) and "全部" or (lf .. " – " .. lt)
    row_button(g, "lesson", CX, y, CW, 48, "课次范围", val)
    nav("lesson")
    y = y + 48 + S.md
  elseif s.scope == "book" then
    local note = "语境卡按整册，不分课次"
    g:text(CX, y + 22, note, { font = pick_line(note, CW, L.mini), valign = "middle" })
    y = y + 40
  end

  -- 当前范围小结：一眼看到这一组有多少张、还剩多少
  local mode = s.mode
  local learned, total = scope_progress(mode)
  local remain = count_due(mode, s.book)
  local by = bottom_y() - 132
  local top = y + S.md
  local h = by - top
  if h >= 92 then
    g:rect(CX, top, CW, h, { radius = S.radius_lg, line_width = S.line })
    local head = scope_label() .. ((is_word and " · 单词") or " · 语境")
    g:text(CX + S.md, top + 24, head, {
      font = pick_line(head, CW - 2 * S.md, L.small), valign = "middle",
    })
    local pct = (total > 0) and (learned * 100 // total) or 0
    g:text(CX + CW - S.md, top + 24, pct .. "%", {
      font = font(18), align = "right", valign = "middle",
    })
    progress_bar(g, CX + S.md, top + 42, CW - 2 * S.md, (total > 0) and (learned / total) or 0)
    -- 下面每块按 cy 逐行往下排，不再用「从卡片底部往上减」的固定坐标。
    -- 以前「累计 / 连续天数」定在 top+112，三栏数字定在 top+h-84，
    -- 卡片高一点就正好压在一起。现在放着就不画，不会再重叠。
    local limit = top + h - 12
    local cy = top + 58
    if cy + 30 <= limit then
      local gd = s.goal or K.daily_goal
      local dn = math.min(s.done or 0, gd)
      local l1 = "今日 " .. dn .. " / " .. gd .. " 张"
      g:text(CX + S.md, cy + 6, l1, { font = font(16), valign = "middle" })
      progress_bar(g, CX + S.md, cy + 16, CW - 2 * S.md, (gd > 0) and (dn / gd) or 0)
      cy = cy + 30
    end
    if cy + 24 <= limit then
      local l2 = "累计 " .. (s.days_total or 0) .. " 天　连续 "
        .. streak_now() .. " 天"
      g:text(CX + S.md, cy + 8, l2, {
        font = pick_line(l2, CW - 2 * S.md, L.mini), valign = "middle",
      })
      cy = cy + 24
    end
    local nums = "共 " .. total .. " 张　已学 " .. learned .. "　待复习 " .. remain
    if cy + 52 <= limit then
      -- 三个数字：分成三栏，标清标签
      local num_y = cy + 16
      g:rect(CX + S.md, num_y - 12, CW - 2 * S.md, 1, { fill = true })
      local cols = { { total .. " 张", "范围内共" }, { tostring(learned), "已学" },
        { tostring(remain), "待复习" } }
      local cw3 = (CW - 2 * S.md) // 3
      for ci = 1, 3 do
        local ccx = CX + S.md + cw3 * (ci - 1) + cw3 // 2
        if ci > 1 then
          g:rect(CX + S.md + cw3 * (ci - 1), num_y - 2, 1, 44, { fill = true })
        end
        g:text(ccx, num_y + 8, cols[ci][1], {
          font = pick_line(cols[ci][1], cw3 - 8, { 26, 22, 20 }),
          align = "center", valign = "middle",
        })
        g:text(ccx, num_y + 30, cols[ci][2], {
          font = font(TX.note), align = "center", valign = "middle",
        })
      end
    elseif cy + 22 <= limit then
      -- 真的放不下才并成一行，不硬塞
      g:text(CX + S.md, cy + 11, nums, {
        font = pick_line(nums, CW - 2 * S.md, L.mini), valign = "middle",
      })
    end
  end
end

-- 第 2 页：学习任务（每日目标 / 混词复习 / 正面显示）
local function settings_task(g, s, is_word)
  local y = page_head(g, "学习任务")
  local goal = s.goal or K.daily_goal
  row_button(g, "goal", CX, y, CW, 48, "每日目标", goal .. " 张 / 天")
  nav("goal")
  y = y + 48 + S.lg

  y = section_label(g, CX, y, CW, "混词复习")
  local note1 = "新词、到期卡、以前答错的词合成一组一起过"
  g:text(CX, y + 10, note1, {
    font = pick_line(note1, CW, L.mini), valign = "middle",
  })
  y = y + 26
  local half = (CW - S.md) // 2
  chip(g, "recall_on", CX, y, half, 44, "混词复习", s.recall ~= false)
  chip(g, "recall_off", CX + half + S.md, y, half, 44, "只按计划", s.recall == false)
  nav("recall_on", "recall_off")
  y = y + 44 + S.lg

  if is_word then
    y = section_label(g, CX, y, CW, "卡片先显示")
    local note2 = "先看中文时只给词性和翻译，用法、变格翻面才出现"
    g:text(CX, y + 10, note2, {
      font = pick_line(note2, CW, L.mini), valign = "middle",
    })
    y = y + 26
    chip(g, "front_ru", CX, y, half, 44, "先看俄语", s.front ~= "zh")
    chip(g, "front_zh", CX + half + S.md, y, half, 44, "先看中文", s.front == "zh")
    nav("front_ru", "front_zh")
    y = y + 44 + S.lg
  end

  -- 每天最多引入几个新词：避免一次灌太多陌生词，复习量被新词挤爆
  y = section_label(g, CX, y, CW, "每天新词上限")
  local ncap = s.new_cap or 10
  local w4 = (CW - 3 * S.sm) // 4
  local ncaps = { { 5, "5 个" }, { 10, "10 个" }, { 20, "20 个" }, { 0, "不限" } }
  for i = 1, 4 do
    local v, label = ncaps[i][1], ncaps[i][2]
    chip(g, "newcap_" .. v, CX + (i - 1) * (w4 + S.sm), y, w4, 44, label, ncap == v)
  end
  nav("newcap_5", "newcap_10", "newcap_20", "newcap_0")
  y = y + 44 + S.md

  -- 每组最多几张：目标很大时拆成几组，不用一口气过完
  y = section_label(g, CX, y, CW, "每组最多")
  local gcap = s.group_cap or 0
  local w3 = (CW - 2 * S.sm) // 3
  chip(g, "gcap_0", CX, y, w3, 44, "跟随目标", gcap == 0)
  chip(g, "gcap_20", CX + w3 + S.sm, y, w3, 44, "20 张", gcap == 20)
  chip(g, "gcap_40", CX + 2 * (w3 + S.sm), y, w3, 44, "40 张", gcap == 40)
  nav("gcap_0", "gcap_20", "gcap_40")
end

-- 第 3 页：进度与坚持天数
local function settings_stats(g, s, is_word)
  local y = page_head(g, "进度")
  local mode = s.mode
  local learned, total = scope_progress(mode)
  local remain = count_due(mode, s.book)
  local leech = count_leech(mode)
  local unk_n = pool_active and pool_unk_count(mode) or unk_count(s, mode, s.book)
  local goal = s.goal or K.daily_goal

  -- 三块内容按剩余高度均匀铺开，块间留同样的空，整页上下平衡
  local bottom = bottom_y() - 108
  local h1, sect, h2, h3 = 152, 26, 176, 96
  local gap = (bottom - y - (h1 + sect + h2 + h3)) // 2
  if gap < 18 then gap = 18 elseif gap > 54 then gap = 54 end

  -- 块 1：总进度 + 今日进度
  g:rect(CX, y, CW, h1, { radius = S.radius_lg, line_width = S.line })
  local head = (is_word and "单词" or "语境") .. " 已学 " .. learned .. " / " .. total .. " 张"
  local pct = (total > 0) and (learned * 100 // total) or 0
  local pf = font(26)
  local pw = pf:measure(pct .. "%")
  g:text(CX + S.md, y + 32, head, {
    font = pick_line(head, CW - 3 * S.md - pw, L.small), valign = "middle",
  })
  g:text(CX + CW - S.md, y + 32, pct .. "%", {
    font = pf, align = "right", valign = "middle",
  })
  progress_bar(g, CX + S.md, y + 56, CW - 2 * S.md, (total > 0) and (learned / total) or 0)
  g:rect(CX + S.md, y + 78, CW - 2 * S.md, 1, { fill = true })

  local dl = "今日 " .. math.min(s.done or 0, 999) .. " / " .. goal .. " 张"
  local rbw, rbh = 56, 28
  local rbx = CX + CW - S.md - rbw
  g:text(CX + S.md, y + 106, dl, {
    font = pick_line(dl, CW - 2 * S.md - rbw - 12, { 22, 20 }), valign = "middle",
  })
  g:rect(rbx, y + 92, rbw, rbh, { radius = rbh // 2, line_width = 1 })
  register("reset_today", rbx - 8, y + 84, rbw + 16, rbh + 16)
  g:text(rbx + rbw // 2, y + 92 + rbh // 2, "重置", {
    font = font(TX.note), align = "center", valign = "middle",
  })
  local ok = (s.done or 0) >= goal
  local t3 = ok and "今天的目标已完成" or ("还差 " .. (goal - (s.done or 0)) .. " 张达成今天目标")
  g:text(CX + S.md, y + 132, t3, {
    font = pick_line(t3, CW - 2 * S.md, { 18, 16 }), valign = "middle",
  })
  y = y + h1 + gap

  -- 块 2：坚持天数（两个数字并排，下面一行小字说明）
  y = section_label(g, CX, y, CW, "坚持天数")
  local half = (CW - S.md) // 2
  g:rect(CX, y, CW, h2, { radius = S.radius_lg, line_width = S.line })
  g:rect(CX + half, y + 26, 1, 84, { fill = true })
  local function day_num(x, value, label)
    local v = tostring(value)
    g:text(x + half // 2, y + 60, v, {
      font = pick_line(v, half - 2 * S.md, { 48, 40, 32, 26 }),
      align = "center", valign = "middle",
    })
    g:text(x + half // 2, y + 104, label, {
      font = font(TX.note), align = "center", valign = "middle",
    })
  end
  day_num(CX, s.days_total or 0, "累计背词天数")
  day_num(CX + half + S.md, streak_now(), "连续天数")
  g:rect(CX + S.md, y + 130, CW - 2 * S.md, 1, { fill = true })
  local note = "完成当天目标的 " .. goal .. " 张才计一天"
  g:text(CX + CW // 2, y + 152, note, {
    font = pick_line(note, CW - 2 * S.md, { 18, 16 }),
    align = "center", valign = "middle",
  })
  y = y + h2 + gap

  -- 块 3：待复习 / 待巩固 / 生词本，三栏并排
  local w3 = (CW - 2 * S.md) // 3
  g:rect(CX, y, CW, h3, { radius = S.radius_lg, line_width = S.line })
  local cols = { { tostring(remain), "待复习" }, { tostring(leech), "待巩固" },
    { tostring(unk_n), "生词本" } }
  for ci = 1, 3 do
    local ccx = CX + w3 * (ci - 1) + w3 // 2
    if ci > 1 then
      g:rect(CX + w3 * (ci - 1), y + 18, 1, h3 - 36, { fill = true })
    end
    g:text(ccx, y + 40, cols[ci][1], {
      font = pick_line(cols[ci][1], w3 - 12, { 30, 26, 22 }),
      align = "center", valign = "middle",
    })
    g:text(ccx, y + 74, cols[ci][2], {
      font = font(TX.note), align = "center", valign = "middle",
    })
  end
end

-- 语境卡设置页的一条小提示：说明例句里的词可以长按查词。
-- 做成一个带「?」的小框，比一行平文更容易被看到
local function draw_ctx_tip(g)
  local tip = "长按例句里的任意单词，可以弹出这个单词的卡片"
  local tf = pick_line(tip, CW - 2 * S.md - 42, { 18, 16 })
  local th = tf.line_height + 24
  local top = status_y() - 96 - 18 - th    -- 紧贴在「开始」按钮上方

  -- 白底 + 细框：不去叠网点。这里只有一行 16 号小字，底上有点会很乱，
  -- 小字压不住纹路，反而不好认
  g:rect(CX, top, CW, th, { radius = S.radius, fill = true, color = 0 })
  g:rect(CX, top, CW, th, { radius = S.radius, line_width = 1 })

  -- 左侧圆形「?」
  local r = 12
  local cx = CX + S.md + r
  g:circle(cx, top + th // 2, r, { line_width = 2 })
  g:text(cx, top + th // 2, "?", {
    font = font(16), align = "center", valign = "middle",
  })
  g:text_box(CX + S.md + 2 * r + 8, top + 12, CW - 2 * S.md - 2 * r - 16, th - 24,
    tip, { font = tf, wrap = "word", line_gap = 2, overflow = "ellipsis" })
end

local function draw_settings(g, is_word)
  -- 设置页一次要画很多不同字号的中文字，真机上每个字形都要现场光栅化；
  -- 先申请延长时间，免得第一帧擦着 on_draw 的时限。
  if ctx_ref and ctx_ref.budget and ctx_ref.budget.extend then ctx_ref.budget:extend() end
  local s = ctx_ref.state
  local unk_n = pool_active and pool_unk_count(s.mode) or unk_count(s, s.mode, s.book)
  draw_header(g, is_word and "单词卡设置" or "语境卡设置", "menu_back", "back")
  nav("menu_back")

  -- 问题反馈：右上角的小字
  local fb = "反馈"
  local fbf = font(16)
  local fbw = fbf:measure(fb)
  local fbx = W - S.margin - 52 - 12
  local fby = S.header_h // 2
  register("feedback", fbx - fbw - 10, fby - 16, fbw + 20, 32)
  g:text(fbx, fby, fb, { font = fbf, align = "right", valign = "middle" })
  g:rect(fbx - fbw, fby + 12, fbw, 1, { fill = true })

  -- 三个板块：单词卡 / 语境卡 / 生词本
  local y = S.header_h + 12
  local tw = (CW - 2 * S.sm) // 3
  tab(g, "mode_word", CX, y, tw, "单词卡", is_word)
  tab(g, "mode_ctx", CX + tw + S.sm, y, tw, "语境卡", not is_word)
  tab(g, "unknown_list", CX + 2 * (tw + S.sm), y, tw, "单词本", false)
  nav("mode_word", "mode_ctx", "unknown_list")

  if ST.set_page == 1 then
    settings_scope(g, s, is_word)
  elseif ST.set_page == 2 then
    settings_task(g, s, is_word)
  else
    settings_stats(g, s, is_word)
  end

  local label = "开始复习"
  if #queue > 0 and (s.qpos or 1) <= #queue then
    label = "继续复习 · 剩 " .. (#queue - (s.qpos or 1) + 1) .. " 张"
  end

  -- 语境卡第 2 页：一条长按查词的小提示。语境卡的例句里每个词都能长按，
  -- 不写一句很多人不知道，所以放在这里，不动其他页。
  -- 没有触摸的机型根本没有「长按」，写了反而误导，所以只在有触摸时显示
  if POINTER and not is_word and ST.set_page == 2 then
    draw_ctx_tip(g)
  end

  settings_footer(g, label)
end

-- 每日目标
-- 每日目标
local GOAL_STEPS = { 10, 15, 20, 30, 40, 60, 80, 100 }

local function draw_goal(g)
  draw_header(g, "每日学习目标", "goal_back", "back")
  nav("goal_back")

  local note = "每天背多少张。一组按「目标减今天已做」的张数安排，到期卡优先。"
  g:text_box(CX, S.header_h + 16, CW, 52, note, {
    font = font(18), wrap = "word", line_gap = 4,
  })

  local y = S.header_h + 78
  g:rect(CX + 80, y, 160, 92, { radius = S.radius_lg, line_width = S.line_bold })
  g:text(CX + 160, y + 40, tostring(ST.tmp_goal), {
    font = font(52), align = "center", valign = "middle",
  })
  g:text(CX + 160, y + 74, "张 / 天", {
    font = font(18), align = "center", valign = "middle",
  })
  action(g, "goal_minus", CX + 8, y + 20, 56, 52, "-", false)
  action(g, "goal_plus", CX + CW - 64, y + 20, 56, 52, "+", false)
  nav("goal_minus", "goal_plus")
  y = y + 92 + S.lg

  y = section_label(g, CX, y, CW, "常用档位")
  local cols = 4
  local cw = (CW - (cols - 1) * S.sm) // cols
  for i, v in ipairs(GOAL_STEPS) do
    local col = (i - 1) % cols
    local row = (i - 1) // cols
    chip(g, "goal_set_" .. v, CX + col * (cw + S.sm), y + row * (44 + S.sm), cw, 44,
      tostring(v), ST.tmp_goal == v)
  end
  nav("goal_set_10", "goal_set_15", "goal_set_20", "goal_set_30")
  nav("goal_set_40", "goal_set_60", "goal_set_80", "goal_set_100")
  y = y + 2 * 44 + S.sm + S.md

  local left = math.max(0, ST.tmp_goal - (ctx_ref.state.done or 0))
  local info = (left > 0)
    and ("今天还差 " .. left .. " 张，一组大约 " .. math.min(left, K.due_cap) .. " 张")
    or "今天的目标已经达成，仍然可以再来一组"
  g:text_box(CX, y, CW, 32, info, {
    font = pick_font(info, CW, 32, L.body, 2), wrap = "word", line_gap = 2,
  })

  -- 按这个目标算一下：当前范围还要多少天
  local s = ctx_ref.state
  local learned, total = scope_progress(s.mode)
  local notyet = math.max(0, total - learned)
  local days = (notyet + ST.tmp_goal - 1) // ST.tmp_goal
  local by = bottom_y() - 80
  local card_y = y + 46
  local card_h = by - 24 - card_y
  if card_h > 110 then
    g:rect(CX, card_y, CW, card_h, { radius = S.radius_lg, line_width = S.line })
    local head = (s.scope == "all") and "全部 6 本" or BOOK_NAME[s.book]
    head = head .. ((s.mode == "word") and " · 单词" or " · 语境")
    g:text(CX + S.md, card_y + 24, head, { font = font(18), valign = "middle" })
    local pct = (total > 0) and (learned * 100 // total) or 0
    g:text(CX + CW - S.md, card_y + 24, "已学 " .. pct .. "%", {
      font = font(18), align = "right", valign = "middle",
    })
    progress_bar(g, CX + S.md, card_y + 40, CW - 2 * S.md,
      (total > 0) and (learned / total) or 0)

    local big = tostring(days) .. " 天"
    local big_y = card_y + 84
    g:text(CX + CW // 2, big_y + 14, big, {
      font = pick_line(big, CW - 2 * S.md, { 52, 44, 36, 30 }), align = "center", valign = "middle",
    })
    local note = "按每天 " .. ST.tmp_goal .. " 张，还剩 " .. notyet .. " 张没学，大约 "
      .. days .. " 天过完一遍"
    g:text_box(CX + S.md, big_y + 48, CW - 2 * S.md, card_h - 96, note, {
      font = pick_font(note, CW - 2 * S.md, card_h - 96, L.small, 4),
      align = "center", wrap = "word", line_gap = 4,
    })
  end
  local bw = (CW - 12) // 2
  action(g, "goal_cancel", CX, by, bw, 72, "取消", false)
  action(g, "goal_ok", CX + bw + 12, by, bw, 72, "确定", true)
  nav("goal_cancel", "goal_ok")
end

-- ------------------------------------------------------------------
-- 选课次
-- ------------------------------------------------------------------

local function draw_lesson(g)
  local s = ctx_ref.state
  local mx = max_lesson()
  draw_header(g, BOOK_NAME[s.book] .. " · 课次", "lesson_back", "back")
  nav("lesson_back")

  local note = "只筛选单词卡，语境卡按整册"
  g:text(CX, S.header_h + 24, note, { font = pick_line(note, CW, L.mini), valign = "middle" })

  local y = S.header_h + 44
  local function stepper(yy, label, minus_id, plus_id, value)
    local lf = font(22)
    g:text(CX + 8, yy + 26, label, { font = lf, valign = "middle" })
    action(g, minus_id, CX + 96, yy, 64, 52, "-", false)
    g:text(CX + 200, yy + 26, tostring(value), {
      font = font(30), align = "center", valign = "middle",
    })
    action(g, plus_id, CX + 300, yy, 64, 52, "+", false)
  end
  stepper(y, "从", "lf_minus", "lf_plus", ST.tmp_lf)
  nav("lf_minus", "lf_plus")
  stepper(y + 72, "到", "lt_minus", "lt_plus", ST.tmp_lt)
  nav("lt_minus", "lt_plus")

  y = y + 152
  chip(g, "lesson_all", CX, y, CW, 48, "全部课次（1–" .. mx .. "）",
    ST.tmp_lf <= 1 and ST.tmp_lt >= mx)
  nav("lesson_all")

  local cnt = 0
  for i = 1, #words do
    local l = words[i].lesson or 0
    if l >= ST.tmp_lf and l <= ST.tmp_lt then cnt = cnt + 1 end
  end
  y = y + 76
  g:text(CX + CW // 2, y + 20, tostring(cnt), {
    font = font(46), align = "center", valign = "middle",
  })
  local unit = "张单词在第 " .. ST.tmp_lf .. "–" .. ST.tmp_lt .. " 课"
  g:text(CX + CW // 2, y + 62, unit, {
    font = pick_line(unit, CW, L.small), align = "center", valign = "middle",
  })

  local by = bottom_y() - 80
  local bw = (CW - 12) // 2
  action(g, "lesson_cancel", CX, by, bw, 72, "取消", false)
  action(g, "lesson_ok", CX + bw + 12, by, bw, 72, "确定", true)
  nav("lesson_cancel", "lesson_ok")
end

-- ------------------------------------------------------------------
-- 生词本
-- ------------------------------------------------------------------


-- ------------------------------------------------------------------
-- 单词本：查阅全库单词（选册 / 课次范围 / 搜中文）
-- ------------------------------------------------------------------

-- 读某册的单词表，单独存一份，别顶掉背单词用的 words
local function wb_load(ctx, bi)
  if WB.key == bi and type(WB.words) == "table" and #WB.words > 0 then return end
  WB.words = read_rows(ctx, "words_" .. BOOK_KEY[bi] .. ".tsv", COLS.word)
  WB.key = bi
  WB.ex, WB.ex_key = nil, nil
  WB.dirty = true
  if ctx.gc then ctx.gc:collect() end
end

-- 例句索引：同册语境表里按词条对齐，点开单词详情时才读
local function wb_load_ex(ctx, bi)
  if WB.ex_key == bi and type(WB.ex) == "table" then return end
  local list = read_rows(ctx, "contexts_" .. BOOK_KEY[bi] .. ".tsv", COLS.ctx)
  local map = {}
  for i = 1, #list do
    local it = list[i]
    local k = norm_ru(headword(it.ru or ""))
    if k ~= "" and map[k] == nil then map[k] = it end
  end
  WB.ex = map
  WB.ex_key = bi
  list = nil
  if ctx.gc then ctx.gc:collect() end
end

local function wb_max_lesson()
  local mx = 1
  if WB.words then
    for i = 1, #WB.words do
      local l = tonumber(WB.words[i].lesson) or 1
      if l > mx then mx = l end
    end
  end
  WB.mx = mx
  return mx
end

-- ------------------------------------------------------------------
-- 长按例句里的词：高亮 + 查这张词条
-- ------------------------------------------------------------------

-- 查词：先查生词本里已记下的，再查全库；返回词条、册号
-- 词形表：先把例句里出现过的词形（含变格变位）离线算好，
-- 查词时一次命中，不再靠猜词干。找不到才退回词干比对。
local WF = nil
local function wf_get(ctx)
  if WF then return WF end
  WF = {}
  local raw = ctx.package:read("word_forms.tsv")
  if not raw then return WF end
  -- 每条只存一个整数（册 * 100000 + 序号），不给两千多个词形各建一张表，
  -- 真机上内存紧的时候少几千张小表，长按查词也不会把应用撑崩
  for line in raw:gmatch("[^\n]+") do
    local f, b, i = line:match("^([^\t]+)\t(%d+)\t(%d+)")
    if f and f ~= "" and not WF[f] then
      WF[f] = tonumber(b) * 100000 + tonumber(i)
    end
  end
  raw = nil
  if ctx.gc then ctx.gc:collect() end
  return WF
end

-- 按「册 + 序号」取出那张词卡，顺带确认它确实和查询词同源，防止表里出错
local function card_at(ctx, b, i)
  if b < 1 or b > NBOOK then return nil end
  local data
  if type(WB.words) == "table" and WB.key == b then
    data = WB.words
  else
    data = read_rows(ctx, "words_" .. BOOK_KEY[b] .. ".tsv", COLS.word)
  end
  local it = type(data) == "table" and data[i] or nil
  return it, data and #data or nil
end

-- 长按查词的第一步：先查词形表，再查当前这一册。绝大多数情况到这就命中。
-- 以前没命中时会把另外五册一口气全读进来逐词比对（近 1 MB），
-- 一次按键回调里干完必然超时，应用就被结束了。其余册交给 LOOK.next_book 慢慢查。
local LOOK = {}


-- 一次只读一册来找剩下的（长按后由 LOOK 驱动，每步一个回调）
LOOK.next_book = function(ctx)
  local q = LOOK.q
  if not q then return end
  -- 一次只读一册：读卡和解行都是真机上最贵的步骤，不能一口气干完
  local b = q.b
  while b <= NBOOK and b == q.book0 do b = b + 1 end   -- 当前这册已经查过
  if b > NBOOK then
    LOOK.finish(ctx)
    return
  end
  q.b = b + 1

  local data
  local ok = pcall(function()
    data = read_rows(ctx, "words_" .. BOOK_KEY[b] .. ".tsv", COLS.word)
  end)
  if ok and type(data) == "table" then
    local it, bb, ii, nn, sc = LOOK.scan(data, q.key, b)
    data = nil
    if ctx.gc then ctx.gc:collect() end
    if sc > q.best_sc then
      q.best, q.best_b, q.best_i, q.best_n, q.best_sc = it, bb, ii, nn, sc
    end
  end

  if q.best_sc >= 3 or q.b > NBOOK then
    LOOK.finish(ctx)
  else
    LOOK.timer = ctx:after(1, LOOK.run)   -- 下一册交给下一个回调
  end
end

LOOK.run = function(ctx)
  if not LOOK.q then return end
  if LOOK.q.best_sc >= 3 or LOOK.q.b > NBOOK then
    LOOK.finish(ctx)
  else
    LOOK.next_book(ctx)
  end
end

LOOK.finish = function(ctx)
  local q = LOOK.q
  LOOK.q = nil
  LOOK.active = false          -- 查完了，不再显示「查询中」
  if not q then return end
  if q.best_sc >= 2 then
    ST.pick_entry, ST.pick_book = q.best, q.best_b
    ST.pick_idx, ST.pick_total = q.best_i, q.best_n
    ST.pick_none = false
  else
    ST.pick_entry, ST.pick_book, ST.pick_idx, ST.pick_total = nil, nil, nil, nil
    ST.pick_none = true
  end
  ctx:invalidate()
end

-- 在某册数据里按分数找最接近的词条；完全一致立刻返回 3
LOOK.scan = function(data, key, b)
  if type(data) ~= "table" then return nil, nil, nil, nil, 0 end
  local best, best_i, best_sc = nil, nil, 0
  for i = 1, #data do
    local it = data[i]
    local hw = fold_ru(headword(it.russian or ""))
    if hw == key then return it, b, i, #data, 3 end
    local sc = word_score(key, hw)
    if sc > best_sc then best, best_i, best_sc = it, i, sc end
  end
  return best, b, best_i, #data, best_sc
end


-- 画一句俄语，目标词下面一条粗线（荧光笔）；返回每个词的屏幕框，供点按 / 长按命中
draw_ru_line = function(g, x, y, w, h, text, f, target, line_gap)
  local rows = layout_words(text, f, w, line_gap)
  local lh = f.line_height + (line_gap or 0)
  local boxes = {}
  local yy = y
  local key = target and norm_ru(target) or nil
  local hl = ST.pick_word and norm_ru(ST.pick_word) or nil
  for r = 1, #rows do
    local row = rows[r]
    for k = 1, #row.words do
      local wd = row.words[k]
      local wx, wy = x + wd.x, yy
      local nw = norm_ru(wd.text)
      if (key and nw == key) or (hl and nw == hl) then
        -- 荧光笔：整行下方一条粗横线，落在行间空隙里，不压字
        g:rect(wx, wy + lh - 7, math.max(10, wd.w), 5, { fill = true })
      end
      pick_seq = pick_seq + 1
      local pid = "pick_" .. pick_seq
      PICKW[pid] = wd.text
      -- 纵向各让出一点，手指好落
      register(pid, wx - 2, wy - 2, math.max(14, wd.w + 4), f.line_height + 4)
      boxes[#boxes + 1] = { w = wd.text, x = wx, y = wy, bw = math.max(12, wd.w), bh = f.line_height }
    end
    yy = yy + lh
    if yy > y + h then break end
  end
  -- 用正常的文字绘制，保证字形与测量一致
  g:text_box(x, y, w, h, text, {
    font = f, wrap = "word", line_gap = line_gap or 0, overflow = "clip",
  })
  return boxes
end

-- 句子按行折好，记住每个词落在第几行的哪个位置，用来画荧光笔
layout_words = function(text, f, maxw, gap)
  local rows = {}
  local row, used = { words = {}, w = 0 }, 0
  local i = 1
  local space = f:measure(" ")
  while i <= #text do
    local b = text:byte(i)
    local ch_len = 1
    if b >= 240 then ch_len = 4 elseif b >= 224 then ch_len = 3 elseif b >= 192 then ch_len = 2 end
    if is_word_byte(b) then
      local j = i
      while j <= #text and is_word_byte(text:byte(j)) do j = j + 1 end
      local w = text:sub(i, j - 1)
      local ww = f:measure(w)
      if row.w > 0 and used + space + ww > maxw then
        rows[#rows + 1] = row
        row, used = { words = {}, w = 0 }, 0
      end
      if row.w > 0 then used = used + space end
      row.words[#row.words + 1] = { text = w, x = used, w = ww }
      used = used + ww
      row.w = used
      i = j
    else
      local ch = text:sub(i, i + ch_len - 1)
      local cw = f:measure(ch)
      if ch == "\n" then
        rows[#rows + 1] = row
        row, used = { words = {}, w = 0 }, 0
        i = i + ch_len
      else
        if row.w > 0 and used + cw > maxw then
          rows[#rows + 1] = row
          row, used = { words = {}, w = 0 }, 0
        end
        -- 空格只占位，不单独成词；其他标点挂在这一行末尾
        used = used + cw
        row.w = used
        i = i + ch_len
      end
    end
  end
  rows[#rows + 1] = row
  return rows
end

-- 按当前册 / 课次 / 搜索词筛出要显示的行
local function wb_build(ctx)
  wb_load(ctx, WB.book)
  local q = WB.query or ""
  local n = #(WB.words or {})
  local out = {}
  local nq = (q ~= "") and norm_ru(q) or nil
  local use_sel = false
  for _ in pairs(WB.sel or {}) do use_sel = true break end
  for i = 1, n do
    local it = WB.words[i]
    local l = tonumber(it.lesson) or 1
    local hit
    if q == "" then
      hit = (not use_sel) or (WB.sel[l] == true)
    else
      -- 有搜索词就查整册：中文包含这个词，或俄语拼写里包含
      hit = (it.chinese or ""):find(q, 1, true) ~= nil
        or ((nq ~= nil) and norm_ru(it.russian or ""):find(nq, 1, true) ~= nil)
    end
    if hit then out[#out + 1] = i end
  end
  WB.list = out
  WB.page = 1
  WB.dirty = false
end

-- 搜索框下的候选：先按中文命中，没有再按俄语命中
local function wb_suggest()
  local out = {}
  local q = WB.query or ""
  if q == "" or type(WB.list) ~= "table" then return out end
  local nq = norm_ru(q)
  for k = 1, #WB.list do
    local it = WB.words[WB.list[k]]
    if (it.chinese or ""):find(q, 1, true) then
      out[#out + 1] = WB.list[k]
      if #out >= 3 then return out end
    end
  end
  for k = 1, #WB.list do
    local it = WB.words[WB.list[k]]
    if norm_ru(it.russian or ""):find(nq, 1, true) then
      out[#out + 1] = WB.list[k]
      if #out >= 3 then return out end
    end
  end
  return out
end

-- 打开系统的文字输入。2.9 起有停靠输入，可以边打边看候选；没有就退回整页输入
local function wb_start_search(ctx)
  local ok = false
  if ctx.input and ctx.input.edit then
    local ed = ctx.input:edit({
      rect = { x = WB.box.x, y = WB.box.y, w = WB.box.w, h = WB.box.h },
      text = WB.query or "",
      placeholder = "输入中文搜俄语",
      max_chars = 24,
      enter = "search",
      on_change = function(c, text)
        WB.query = text or ""
        WB.dirty = true
        c:invalidate()
      end,
      on_end = function(c, text, how)
        WB.ed = nil
        WB.query = text or ""
        WB.dirty = true
        c:invalidate()
      end,
    })
    if ed then
      WB.ed = ed
      ok = true
    end
  end
  if ok then return true end
  ctx.input:text({ title = "输入中文搜俄语", text = WB.query or "", max_bytes = 48 },
    function(c, text)
      WB.query = text or ""
      WB.dirty = true
      c:invalidate()
    end)
  return true
end

local function mini_button(g, id, x, y, w, h, label, filled)
  register(id, x, y, w, h)
  local f = pick_line(label, w - 12, { 20, 18, 16 })
  if filled then
    g:rect(x, y, w, h, { fill = true, radius = 6 })
    g:text(x + w // 2, y + h // 2, label,
      { font = f, align = "center", valign = "middle", color = 0 })
  else
    g:rect(x, y, w, h, { radius = 6, line_width = 1 })
    g:text(x + w // 2, y + h // 2, label, { font = f, align = "center", valign = "middle" })
  end
  if is_focused(id) then focus_ring(g, x, y, w, h) end
end

-- 一行单词：课次 + 俄语 + 中文；两栏定宽，放不下各自截断，中间一定留出空隙
local function word_row(g, x, y, w, h, it, lesson_no)
  local numf = font(16)
  local num = fit_text(numf, tostring(math.floor(tonumber(lesson_no) or 0)), 22)
  g:text(x + 2, y + h // 2, num, { font = numf, valign = "middle" })
  local ru = headword(it.russian or "")
  local zh = it.chinese or ""
  local room = w - 34 - S.md
  local ru_w = room * 46 // 100
  local zh_w = room - ru_w
  local ruf = font(24, true)
  local zhf = font(22, has_accent(zh))
  local mid = y + h // 2
  g:text(x + 28, mid, fit_text(ruf, ru, ru_w), { font = ruf, valign = "middle" })
  g:text(x + w - 6, mid, fit_text(zhf, zh, zh_w),
    { font = zhf, align = "right", valign = "middle" })
end

-- 单词本首屏：一排排的「课次 + 俄语 + 中文」表格
local function draw_wordbook(g)
  local ctx = ctx_ref
  if WB.dirty or type(WB.list) ~= "table" then wb_build(ctx) end
  wb_max_lesson()

  draw_header(g, "单词本", "wb_back", "back", #WB.list .. " 个")
  nav("wb_back")

  -- 两个入口：查阅单词 / 生词本
  local y = S.header_h + 6
  local half = (CW - S.sm) // 2
  chip(g, "wb_tab_dict", CX, y, half, 36, "单词本", true)
  chip(g, "wb_tab_unk", CX + half + S.sm, y, half, 36, "生词本", false)
  nav("wb_tab_dict", "wb_tab_unk")
  y = y + 42

  -- 选课：册与课次合在一处，标题行就写清了当前范围
  local n_sel = 0
  local items = {}
  for n = 1, WB.mx do
    if WB.sel[n] then n_sel = n_sel + 1; items[#items + 1] = tostring(n) end
  end
  local range
  if n_sel == 0 then
    range = BOOK_NAME[WB.book] .. " · 整册 " .. WB.mx .. " 课"
  elseif n_sel <= 3 then
    range = BOOK_NAME[WB.book] .. " · 第 " .. table.concat(items, "、") .. " 课"
  else
    range = BOOK_NAME[WB.book] .. " · 已选 " .. n_sel .. " 课"
  end
  register("wb_range", CX, y, CW, 40)
  g:rect(CX, y, CW, 40, { radius = S.radius, line_width = S.line })
  local rf = pick_line(range, CW - 90, { 22, 20, 18 })
  g:text(CX + 12, y + 20, range, { font = rf, valign = "middle" })
  g:polyline({ CX + CW - 26, y + 15, CX + CW - 18, y + 23, CX + CW - 26, y + 31 },
    { line_width = S.line_bold })
  nav("wb_range")
  y = y + 46

  -- 搜索框
  local sh = 40
  g:rect(CX, y, CW, sh, { radius = S.radius, line_width = S.line })
  g:circle(CX + 18, y + sh // 2 - 1, 6, { line_width = S.line })
  g:rect(CX + 23, y + sh // 2 + 5, 7, S.line, { fill = true })
  register("wb_search", CX, y, CW, sh)
  WB.box.x, WB.box.y, WB.box.w, WB.box.h = CX + 32, y + 5, CW - 72, sh - 10
  if not WB.ed then
    local q = WB.query or ""
    local shown = (q ~= "") and q or "搜中文查俄语"
    local f = pick_line(shown, CW - 92, L.small)
    g:text(CX + 36, y + sh // 2, shown, { font = f, valign = "middle" })
  end
  if (WB.query or "") ~= "" then
    register("wb_clear", CX + CW - 38, y, 38, sh)
    g:text(CX + CW - 19, y + sh // 2, "×",
      { font = font(24), align = "center", valign = "middle" })
  end
  nav("wb_search")
  y = y + sh + 4

  -- 候选：打进去的字，立刻给中文 + 对应的俄语词
  local sug = wb_suggest()
  if #sug > 0 then
    local sh2 = 34
    for k = 1, #sug do
      local i = sug[k]
      local it = WB.words[i]
      local yy = y + (k - 1) * (sh2 + 3)
      register("wb_row_" .. i, CX, yy, CW, sh2)
      g:rect(CX, yy, CW, sh2, { radius = 6, line_width = 1 })
      local zh = it.chinese or ""
      g:text(CX + 8, yy + sh2 // 2, zh, {
        font = pick_line(zh, CW // 2 - 12, { 20, 18, 16 }), valign = "middle",
      })
      local ru = headword(it.russian or "")
      g:text(CX + CW - 8, yy + sh2 // 2, ru, {
        font = pick_line(ru, CW // 2 - 20, { 20, 18, 16 }),
        align = "right", valign = "middle",
      })
    end
    y = y + #sug * (sh2 + 3) + 2
  end

  -- 列表：键盘弹出时只画到键盘上沿
  local kb = 0
  if WB.ed then kb = math.min(340, H * 42 // 100) end
  local pagebar = (kb == 0) and 46 or 0
  local bottom = math.min(bottom_y() - pagebar, H - kb - 8)
  local rowh = 46
  local per = (bottom - y) // rowh
  if per < 2 then per = 2 end
  if per > 14 then per = 14 end
  local pages = math.max(1, (#WB.list + per - 1) // per)
  if WB.page > pages then WB.page = pages end
  if WB.page < 1 then WB.page = 1 end
  local from = (WB.page - 1) * per + 1
  local to = math.min(#WB.list, from + per - 1)

  if #WB.list == 0 then
    local msg = ((WB.query or "") ~= "") and "这一册没有含这个词的释义"
      or "这个范围里没有单词"
    empty_state(g, msg)
  else
    for k = from, to do
      local i = WB.list[k]
      local it = WB.words[i]
      local yy = y + (k - from) * rowh
      register("wb_row_" .. i, CX, yy, CW, rowh - 2)
      word_row(g, CX, yy, CW, rowh, it, it.lesson)
      g:rect(CX, yy + rowh - 2, CW, 1, { fill = true })
    end
  end

  -- 翻页
  if kb == 0 then
    local by = bottom_y() - 44
    mini_button(g, "wb_prev", CX, by, 80, 38, "上一页", false)
    mini_button(g, "wb_next", CX + CW - 80, by, 80, 38, "下一页", false)
    nav("wb_prev", "wb_next")
    local pg = WB.page .. " / " .. pages
    g:text(CX + CW // 2, by + 19, pg, {
      font = font(18), align = "center", valign = "middle",
    })
  end
end

-- 选课：选册 + 勾选要看的课，点哪几课就只出哪几课
local function draw_wbrange(g)
  local ctx = ctx_ref
  wb_load(ctx, WB.tbook)
  local mx = wb_max_lesson()

  draw_header(g, "选课", "wbr_back", "back")
  nav("wbr_back")

  local y = S.header_h + 10

  -- 选册：两行三列
  local w3 = (CW - 2 * S.sm) // 3
  for b = 1, NBOOK do
    local col = (b - 1) % 3
    local row = (b - 1) // 3
    chip(g, "wb_book_" .. b, CX + col * (w3 + S.sm), y + row * 42, w3, 36,
      BOOK_NAME[b], WB.tbook == b)
  end
  nav("wb_book_1", "wb_book_2", "wb_book_3", "wb_book_4", "wb_book_5", "wb_book_6")
  y = y + 2 * 42 + 6

  -- 课次格：点一课选一课，再点取消；「全选」把整册都勾上
  local sel_n = 0
  for n = 1, mx do if WB.sel[n] then sel_n = sel_n + 1 end end
  local head = "选课（已选 " .. sel_n .. " 课）"
  g:text(CX, y + 10, head, { font = font(TX.sec), valign = "middle" })
  mini_button(g, "wb_range_all", CX + CW - 108, y - 4, 108, 32,
    (sel_n == mx) and "全不选" or "全选", false)
  nav("wb_range_all")
  y = y + 30

  local per_row = 6
  local cw = (CW - (per_row - 1) * 4) // per_row
  local rows = (mx + per_row - 1) // per_row
  local bottom_limit = bottom_y() - 128
  local rh = 40
  if y + rows * (rh + 4) > bottom_limit then
    rh = math.max(28, (bottom_limit - y) // rows - 4)
  end
  for n = 1, mx do
    local col = (n - 1) % per_row
    local row = (n - 1) // per_row
    local cx = CX + col * (cw + 4)
    local cy = y + row * (rh + 4)
    chip(g, "wb_les_" .. n, cx, cy, cw, rh, tostring(n), WB.sel[n] == true)
    nav("wb_les_" .. n)
  end
  y = y + rows * (rh + 4) + 6

  -- 这一选择有多少词，一眼看到
  local cnt = 0
  if WB.words then
    for i = 1, #WB.words do
      local l = tonumber(WB.words[i].lesson) or 1
      if sel_n == 0 or WB.sel[l] then cnt = cnt + 1 end
    end
  end
  local line
  if sel_n == 0 then
    line = "没勾课 = 整册 " .. cnt .. " 个词"
  else
    line = "已选 " .. sel_n .. " 课 · " .. cnt .. " 个词 · " .. BOOK_NAME[WB.tbook]
  end
  g:text(CX, y + 10, line, { font = font(TX.sec), valign = "middle" })
  y = y + 30

  -- 这一选择里的词，当场预览几个，不用反复进出确认
  local lim = bottom_y() - 108
  local rowh = 44
  local can = (lim - y) // rowh
  if can > 0 then
    local shown = 0
    if WB.words then
      for i = 1, #WB.words do
        local l = tonumber(WB.words[i].lesson) or 1
        if sel_n == 0 or WB.sel[l] then
          if shown >= can then break end
          local it = WB.words[i]
          local yy = y + shown * rowh
          word_row(g, CX, yy, CW, rowh, it, l)
          g:rect(CX, yy + rowh - 2, CW, 1, { fill = true })
          shown = shown + 1
        end
      end
    end
  end

  local by = bottom_y() - 76
  local bw = (CW - 12) // 2
  action(g, "wb_range_cancel", CX, by, bw, 64, "取消", false)
  action(g, "wb_range_ok", CX + bw + 12, by, bw, 64, "确定", true)
  nav("wb_range_cancel", "wb_range_ok")
end

-- 单词详情：释义 / 用法 / 变格变位，翻一页看例句
local function draw_wcard(g)
  local it = (WB.ci and WB.words and WB.words[WB.ci]) or nil
  draw_header(g, "单词详情", "wc_back", "back")
  nav("wc_back")
  if not it then
    empty_state(g, "没有这张卡")
    return
  end

  local y = S.header_h + 10
  local half = (CW - S.sm) // 2
  chip(g, "wc_p1", CX, y, half, 40, "释义 · 用法", WB.cpage == 1)
  chip(g, "wc_p2", CX + half + S.sm, y, half, 40, "例句", WB.cpage == 2)
  nav("wc_p1", "wc_p2")
  y = y + 48

  local top = y
  local bottom = bottom_y() - 8

  if WB.cpage == 1 then
    local hh = 130
    CR.inner_card(g, CX, top, CW, hh)
    g:text(CX + 12, top + 20, "俄语", { font = font(16), valign = "middle" })
    local ru = it.russian or ""
    g:text_box(CX + 12, top + 30, CW - 24, 58, ru, {
      font = pick_font(ru, CW - 34, 58, { 40, 34, 30, 26, 24, 22 }, 2),
      align = "center", valign = "middle", wrap = "word", overflow = "ellipsis",
    })
    local meta = it.pos or ""
    if it.gender and it.gender ~= "" and not meta:find(it.gender, 1, true) then
      meta = meta .. " · " .. it.gender
    end
    if it.lesson then meta = meta .. " · 第 " .. tostring(math.floor(it.lesson)) .. " 课" end
    g:text(CX + CW // 2, top + hh - 20, meta, {
      font = pick_line(meta, CW - 24, L.mini), align = "center", valign = "middle",
    })

    local cy = top + hh + S.md
    local ch = 92
    CR.inner_card(g, CX, cy, CW, ch)
    g:text(CX + 12, cy + 20, "中文", { font = font(16), valign = "middle" })
    local zh = it.chinese or ""
    g:text_box(CX + 12, cy + 30, CW - 24, ch - 40, zh, {
      font = pick_font(zh, CW - 34, ch - 40, { 32, 28, 26, 22, 20 }, 3),
      align = "center", valign = "middle", wrap = "word", line_gap = 3,
      overflow = "ellipsis",
    })

    draw_sections(g, CX, CW, cy + ch + S.md, bottom, {
      { label = "用法", text = it.usageNotes },
      { label = "变格 / 变位", text = it.formsNote },
    })
    return
  end

  -- 例句页：同册语境表里的那条 + 词条自带的例句
  local items = {}
  local ex = WB.cex
  if type(ex) == "table" and ex.sentence and ex.sentence ~= "" then
    items[#items + 1] = { ru = ex.sentence, zh = ex.translation or "", note = ex.trap or "" }
  end
  if it.exampleRu and it.exampleRu ~= "" then
    items[#items + 1] = { ru = it.exampleRu, zh = it.exampleZh or "", note = "" }
  end
  if it.example2Ru and it.example2Ru ~= "" then
    items[#items + 1] = { ru = it.example2Ru, zh = it.example2Zh or "", note = "" }
  end

  if #items == 0 then
    empty_state(g, "这一册暂时没有这个词的例句")
    return
  end

  local per = math.min(#items, 3)
  local gap = S.sm
  local h = (bottom - top - (per - 1) * gap) // per
  if h > 260 then h = 260 end
  if h < 90 then h = 90 end
  local yy = top
  for k = 1, per do
    local x = items[k]
    CR.inner_card(g, CX, yy, CW, h)
    g:rect(CX + 12, yy + 14, 6, 6, { fill = true })
    g:text(CX + 24, yy + 17, "例句 " .. k, { font = font(16), valign = "middle" })
    local bh = h - 58
    if x.note ~= "" then bh = h - 82 end
    if bh < 24 then bh = 24 end
    local exf = pick_font(x.ru, CW - 34, bh, { 26, 24, 22, 20 }, 4)
    draw_ru_line(g, CX + 12, yy + 30, CW - 24, bh, x.ru, exf, nil, 4)
    local zy = yy + h - (x.note ~= "" and 48 or 26)
    g:text_box(CX + 12, zy, CW - 24, 22, x.zh, {
      font = font(16), wrap = "none", overflow = "ellipsis",
    })
    if x.note ~= "" then
      g:text_box(CX + 12, yy + h - 24, CW - 24, 20, "易错：" .. x.note, {
        font = font(16), wrap = "none", overflow = "ellipsis",
      })
    end
    yy = yy + h + gap
  end
end

local function draw_unknown(g)
  local s = ctx_ref.state
  local is_pool = pool_active
  local mode = ST.unk_mode or s.mode
  local arr = (mode == "word") and words or ctxs
  local n = #arr
  local v = is_pool and (unk_pool or "") or unk_get(s, mode, s.book, n)
  local list = {}
  if ST.unk_tab == 2 then
    -- 已巩固：以前标过不熟、后来答对的卡
    for i = 1, n do
      if v:sub(i, i) ~= "1" and fix_at(s, mode, i) then list[#list + 1] = i end
    end
  else
    for i = 1, n do
      if v:sub(i, i) == "1" then list[#list + 1] = i end
    end
  end

  draw_header(g, "生词本", "unk_back", "back", #list .. " 个")
  nav("unk_back")

  -- 三个页签：单词生词 / 语境生词 / 已巩固
  local y0 = S.header_h + 10
  local tw3 = (CW - 2 * S.sm) // 3
  chip(g, "unk_tab_word", CX, y0, tw3, 40, "单词生词", mode == "word" and ST.unk_tab ~= 2)
  chip(g, "unk_tab_ctx", CX + tw3 + S.sm, y0, tw3, 40, "语境生词", mode == "ctx" and ST.unk_tab ~= 2)
  chip(g, "unk_tab_fixed", CX + 2 * (tw3 + S.sm), y0, tw3, 40, "已巩固", ST.unk_tab == 2)
  nav("unk_tab_word", "unk_tab_ctx", "unk_tab_fixed")

  local sub
  if ST.unk_tab == 2 then
    sub = (is_pool and "全部 6 本" or BOOK_NAME[s.book]) .. " · 以前不熟、现在记住了"
  elseif POINTER then
    sub = (is_pool and "全部 6 本" or BOOK_NAME[s.book]) .. " · 点一行看原卡，长按删除"
  else
    sub = (is_pool and "全部 6 本" or BOOK_NAME[s.book]) .. " · 点一行看原卡"
  end
  g:text(CX, y0 + 62, sub, { font = pick_line(sub, CW, L.mini), valign = "middle" })

  if #list == 0 then
    local msg
    if ST.unk_tab == 2 then
      msg = "还没有已巩固的卡：以前标不熟、后来答对的会记在这里"
    elseif mode == "word" then
      msg = is_pool and "还没有标记「不认识」的单词" or "这一册还没有标记「不认识」的单词"
    else
      msg = is_pool and "还没有标记「不认识」的语境卡" or "这一册还没有标记「不认识」的语境卡"
    end
    empty_state(g, msg)
    local by = bottom_y() - 80
    action(g, "unk_back", CX, by, CW, 72, "返回设置", false)
    return
  end

  local top = S.header_h + 94
  local list_bottom = bottom_y() - 200
  local rowh = 76
  local per_page = math.max(3, (list_bottom - top) // rowh)
  if per_page > S.unk_page then per_page = S.unk_page end

  local pages = (#list + per_page - 1) // per_page
  if ST.unk_page > pages then ST.unk_page = pages end
  if ST.unk_page < 1 then ST.unk_page = 1 end
  local from = (ST.unk_page - 1) * per_page + 1
  local to = math.min(#list, from + per_page - 1)
  for k = from, to do
    local i = list[k]
    local item = arr[i]
    local yy = top + (k - from) * rowh
    register("unk_row_" .. i, CX, yy, CW, rowh - 4)
    g:text(CX + 2, yy + 18, tostring(k), { font = font(16), valign = "middle" })

    -- 俄语和中文并排：左俄语、右中文，各自放不下就降字号
    local ru = headword(item.russian or item.form or "")
    local rf = pick_line(ru, CW // 2 - 34, { 24, 22, 20 })
    g:text(CX + 30, yy + 16, ru, { font = rf, valign = "middle" })
    local zh = (mode == "word") and (item.chinese or "") or (item.zh or "")
    local zhf = pick_line(zh, CW // 2 - 28, { 22, 20, 18 })
    g:text(CX + CW - 12, yy + 16, zh, { font = zhf, align = "right", valign = "middle" })

    local line
    if mode == "word" then
      line = ((is_pool and item.book) and (BOOK_NAME[item.book] .. " · ") or "")
        .. "第 " .. tostring(math.floor(item.lesson or 1)) .. " 课"
    else
      line = ((is_pool and item.book) and (BOOK_NAME[item.book] .. " · ") or "")
        .. (item.sentence or "")
    end
    g:text_box(CX + 30, yy + 36, CW - 44, 26, line, {
      font = font(16), wrap = "none", overflow = "ellipsis",
    })
    g:rect(CX, yy + rowh - 6, CW, 1, { fill = true })
  end

  local by = bottom_y() - 78
  local pager = "第 " .. ST.unk_page .. " / " .. pages .. " 页"
  g:text(CX + CW // 2, by - 22, pager, {
    font = font(16), align = "center", valign = "middle",
  })
  -- 炒冷饭：把生词本（还没记住的）整本重新过一遍，不看到期日
  local total_unk = 0
  for i = 1, n do
    if v:sub(i, i) == "1" then total_unk = total_unk + 1 end
  end
  if total_unk > 0 then
    local cold = "炒冷饭 · 整本重过 " .. total_unk .. " 张"
    action(g, "cold_start", CX, by - 108, CW, 48, cold, true)
    nav("cold_start")
  end
  local bw = (CW - 12) // 2
  action(g, "unk_prev", CX, by, bw, 56, "上一页", false)
  action(g, "unk_next", CX + bw + 12, by, bw, 56, "下一页", false)
  nav("unk_prev", "unk_next")
end

-- 从生词本打开的那张原卡：认识 / 不认识 可以重新判断
local function draw_unkcard(g)
  local s = ctx_ref.state
  local mode = s.mode
  local arr = (mode == "word") and words or ctxs
  local item = ST.unk_i and arr[ST.unk_i]
  local title = (mode == "word") and "生词 · 单词卡" or "生词 · 语境卡"
  draw_header(g, title, "unkcard_back", "back")
  nav("unkcard_back")
  if not item then
    empty_state(g, "这张卡已经不在当前册里了")
    return
  end
  local pref = "u_"
  if mode == "word" then
    if ST.flipped then CR.card_back_word(g, item, pref) else CR.card_front_word(g, item, pref) end
  else
    if ST.flipped then CR.card_back_ctx(g, item, pref) else CR.card_front_ctx(g, item, pref) end
  end
  if ST.flipped then nav("u_unknown", "u_fuzzy", "u_known") end
end

-- ------------------------------------------------------------------
-- 完成 / 反馈 / 出错
-- ------------------------------------------------------------------

local function draw_done(g)
  local s = ctx_ref.state
  local all = (s.scope == "all" and s.all_done)
  draw_header(g, all and "全部 6 本 · 完成" or (BOOK_NAME[s.book] .. " · 完成"), nil, nil)

  local cx = W // 2
  g:circle(cx, 176, 44, { line_width = S.line_bold })
  g:polyline({ cx - 20, 176, cx - 6, 190, cx + 22, 158 }, { line_width = 4 })

  local title = all and "六册都过完了" or "这一组过完了"
  g:text(cx, 250, title, {
    font = pick_line(title, CW, { 32, 30, 26, 22 }), align = "center", valign = "middle",
  })
  local sub = "今天累计 " .. tostring(s.done or 0) .. " 张，认识 "
    .. tostring(s.known or 0) .. " 张"
  g:text(cx, 292, sub, {
    font = pick_line(sub, CW, L.small), align = "center", valign = "middle",
  })
  g:rect(CX, 322, CW, 1, { fill = true })

  local remain = count_due(s.mode, s.book)
  local unk_n = pool_active and pool_unk_count(s.mode) or unk_count(s, s.mode, s.book)
  local half = (CW - 12) // 2
  stat_cell(g, CX, 344, half, 84, tostring(remain) .. " 张", "待复习")
  stat_cell(g, CX + half + 12, 344, half, 84, tostring(unk_n) .. " 个", "生词本")

  -- 目标与坚持：完成当天目标才算一天
  local goal = s.goal or K.daily_goal
  local met = (s.done or 0) >= goal
  local line = met
    and ("已达成今日目标 · 连续 " .. streak_now() .. " 天")
    or ("今日 " .. (s.done or 0) .. " / " .. goal .. " 张，还差 " .. (goal - (s.done or 0)) .. " 张")
  g:text(cx, 452, line, {
    font = pick_line(line, CW, L.small), align = "center", valign = "middle",
  })
  local line2 = "累计背词 " .. (s.days_total or 0) .. " 天"
  g:text(cx, 480, line2, {
    font = pick_line(line2, CW, L.mini), align = "center", valign = "middle",
  })

  local by = bottom_y() - 80
  local bw = (CW - 12) // 2
  local label = (remain > 0) and "再来一组" or "再过一遍"
  action(g, "again", CX, by, bw, 72, label, true)
  action(g, "menu", CX + bw + 12, by, bw, 72, "复习设置", false)
  nav("again", "menu")
end

local function draw_feedback(g)
  draw_header(g, "问题反馈", "fb_back", "back")
  nav("fb_back")
  local intro = "问题反馈、提建议、有新点子，欢迎扫码联系，被采纳有小惊喜。"
  g:text_box(CX, S.header_h + 18, CW, 76, intro, {
    font = font(18), wrap = "word", line_gap = 4,
  })
  local img = ctx_ref.package:image("feedback_qr")
  if img then
    local qx = (W - img.width) // 2
    g:image(img, qx, 168)
    local tip = "扫码联系"
    g:text(W // 2, 168 + img.height + 28, tip, {
      font = pick_line(tip, CW, L.small), align = "center", valign = "middle",
    })
  else
    g:text(W // 2, 300, "二维码加载失败", {
      font = font(22), align = "center", valign = "middle",
    })
  end
  local by = bottom_y() - 80
  action(g, "feedback_close", CX, by, CW, 72, "返回设置", false)
  nav("feedback_close")
end

-- 长按例句里的词：荧光笔高亮 + 这张词的释义浮层
local function pick_close()
  LOOK.q = nil
  LOOK.active = false          -- 用户关掉卡片：后台也不必再查了
  ST.pick_word, ST.pick_box = nil, nil
  ST.pick_entry, ST.pick_book = nil, nil
  ST.pick_idx, ST.pick_total, ST.pick_none = nil, nil, false
end

local function pick_open(ctx, raw)
  local s = ctx.state
  -- 先把卡片弹出来，立刻显示「单词查询中，请稍后」。
  -- 查词可能要读别的册，得花一点时间，不能把这一下卡在按键回调里。
  ST.pick_word = raw
  ST.pick_entry, ST.pick_book = nil, nil
  ST.pick_idx, ST.pick_total, ST.pick_none = nil, nil, false
  LOOK.q = nil
  LOOK.active = false      -- 上一次的「查询中」不能带到这一次

  -- 第一步：词形表 + 当前这一册（不读盘，几乎瞬时）
  local key = fold_ru(word_trim(raw or ""))
  local hit = (key ~= "") and wf_get(ctx)[key] or nil
  if hit then
    local hb, hi = hit // 100000, hit % 100000
    local it, total = card_at(ctx, hb, hi)
    if it and word_score(key, fold_ru(headword(it.russian or ""))) >= 2 then
      ST.pick_entry, ST.pick_book = it, hb
      ST.pick_idx, ST.pick_total = hi, total
      ctx:invalidate()
      return
    end
  end
  local it, bb, ii, nn, sc = LOOK.scan(words, key, s.book)
  if sc >= 3 then
    ST.pick_entry, ST.pick_book = it, bb
    ST.pick_idx, ST.pick_total = ii, nn
    ctx:invalidate()
    return
  end

  -- 还没命中：卡片先留着「查询中」，剩下几册放到后台一册一册查
  LOOK.q = { key = key, raw = raw, b = 1, book0 = s.book,
             best = it, best_b = bb, best_i = ii, best_n = nn, best_sc = sc or 0 }
  LOOK.active = true
  ctx:invalidate()
  LOOK.timer = ctx:after(120, LOOK.run)
end

-- 确认弹层：盖住下半屏，一个说明 + 两个按钮
local function draw_confirm(g)
  if not ST.confirm_kind then return end
  local s = ctx_ref.state
  local title, body, ok_label
  if ST.confirm_kind == "del" then
    local it
    if ST.confirm_i then
      it = ((ST.unk_mode or s.mode) == "word") and words[ST.confirm_i] or ctxs[ST.confirm_i]
    end
    local name = ""
    if it then
      name = headword(it.russian or it.form or "")
      if (ST.unk_mode or s.mode) == "ctx" then name = it.zh or name end
    end
    title = "是否删除本单词"
    body = (name ~= "") and ("「" .. name .. "」会从生词本移除") or "这张卡会从生词本移除"
    ok_label = "删除"
  else
    title = "是否确认重置"
    body = "今天的进度会清零，从 0 张重新开始"
    ok_label = "是"
  end

  -- 遮一层底：稀疏的横向细线压住后面的内容，让弹层立起来
  for yy = 0, H - 1, 12 do
    g:rect(0, yy, W, 1, { fill = true, color = 8 })
  end

  local cw = math.min(CW, 400)
  local x = (W - cw) // 2
  local h = 232
  local y = (H - h) // 2
  g:rect(x + 6, y + 7, cw, h, { radius = S.radius_lg, line_width = 2 })
  g:rect(x, y, cw, h, { radius = S.radius_lg, fill = true, color = 0 })
  g:rect(x, y, cw, h, { radius = S.radius_lg, line_width = S.line_bold })

  g:text(x + cw // 2, y + 48, title, {
    font = pick_line(title, cw - 2 * S.lg, L.title),
    align = "center", valign = "middle",
  })
  g:text_box(x + S.lg, y + 76, cw - 2 * S.lg, 56, body, {
    font = pick_font(body, cw - 2 * S.lg, 56, L.small, 2),
    align = "center", valign = "middle", wrap = "word", line_gap = 4,
  })

  local bw = (cw - 3 * S.md) // 2
  action(g, "confirm_no", x + S.md, y + h - 76, bw, 56, "取消", false)
  action(g, "confirm_yes", x + S.md * 2 + bw, y + h - 76, bw, 56, ok_label, true)
  nav("confirm_no", "confirm_yes")
end

-- 长按例句里的词后弹出的那张卡：俄语、中文、词性、用法、例句，可加入生词库
local function pick_in_unk()
  local s = ctx_ref.state
  local it, b, i, n = ST.pick_entry, ST.pick_book, ST.pick_idx, ST.pick_total
  if not it or not b or not i or not n then return false end
  if unk_at(s, "word", b, i, n) then return true end
  -- 「全部 6 本」模式下生词表是六册拼起来的一份，要按偏移量查
  if pool_active and type(pool_off_chars) == "table" and type(unk_pool) == "string" then
    local gi = (pool_off_chars[b] or 0) + i
    if gi >= 1 and gi <= #unk_pool then return unk_pool:sub(gi, gi) == "1" end
  end
  return false
end

local function draw_pick(g)
  if not ST.pick_word then return end
  local it = ST.pick_entry

  local cw = math.min(CW, 420)
  local x = (W - cw) // 2
  -- 整张卡片悬浮在屏幕正中，不再贴底、不再给下半屏铺白
  local h = math.min(H - 130, 560)
  local y = (H - h) // 2

  -- 先铺白把原来那一页抹掉，再叠一层浅网点，得到干净的发灰底。
  -- 光叠网点不行：底下原有的实心黑块（比如“认识”键）会原样透出来，
  -- 比卡片还抢眼。普通帧只有黑白两色，这就是墨水屏上的“虚化”。
  g:rect(0, 0, W, H, { fill = true, color = 0 })
  local masked = false
  if g.pattern then
    local ok = pcall(function()
      g:pattern(0, 0, W, H, { kind = "dot", density = 38 })
    end)
    masked = ok
  end
  if not masked then
    -- 没有点阵能力：用稀疏横线凑出灰底
    if g.pattern then
      pcall(function() g:pattern(0, 0, W, H, { kind = "line", density = 25 }) end)
    end
  end

  -- 投影 + 外框：卡片本身就是一张纸，里面不再套第二层白底
  g:rect(x + 6, y + 8, cw, h, { radius = S.card_r, line_width = 2 })
  g:rect(x, y, cw, h, { radius = S.card_r, fill = true, color = 0 })
  g:rect(x, y, cw, h, { radius = S.card_r, line_width = S.line_bold })

  -- 卡片内侧一道细线，做出双线厚卡片的质感
  g:rect(x + 5, y + 5, cw - 10, h - 10, { radius = S.card_r - 4, line_width = 1 })

  -- 左上角的小标签：写「查词」。居中悬停时不再悬在框外，放进卡片内侧，
  -- 否则卡片贴近屏幕顶部时标签会被切掉
  local tag = "查词"
  local tf = font(16)
  local tw = tf:measure(tag) + 26
  g:rect(x + 18, y + 16, tw, 30, { radius = 15, fill = true })
  g:text(x + 18 + tw // 2, y + 31, tag,
    { font = tf, align = "center", valign = "middle", color = 0 })

  -- 右上角关闭：一个 ✕
  register("pick_close", x + cw - 62, y + 8, 54, 48)
  local ccx, ccy = x + cw - 36, y + 32
  g:polyline({ ccx - 10, ccy - 10, ccx + 10, ccy + 10 }, { line_width = S.line_bold })
  g:polyline({ ccx + 10, ccy - 10, ccx - 10, ccy + 10 }, { line_width = S.line_bold })

  if LOOK.active and not it then
    -- 还在后台查：先告诉用户在查，不要让他以为卡住
    local msg = "单词查询中，请稍后…"
    g:text_box(x + S.lg, y + 120, cw - 2 * S.lg, 120, msg, {
      font = pick_font(msg, cw - 2 * S.lg, 120, L.body, 4),
      align = "center", valign = "middle", wrap = "word", line_gap = 4,
    })
    local note = "正在词库里查找「" .. tostring(ST.pick_word) .. "」"
    g:text(x + cw // 2, y + h - 96, note, {
      font = pick_line(note, cw - 2 * S.lg, L.mini), align = "center", valign = "middle",
    })
    action(g, "pick_close", x + S.lg, y + h - 72, cw - 2 * S.lg, 56, "关闭", false)
    nav("pick_close")
    return
  end

  if ST.pick_none or not it then
    local msg = "词库里没有「" .. tostring(ST.pick_word) .. "」这张词条"
    g:text_box(x + S.lg, y + 120, cw - 2 * S.lg, 120, msg, {
      font = pick_font(msg, cw - 2 * S.lg, 120, L.body, 4),
      align = "center", valign = "middle", wrap = "word", line_gap = 4,
    })
    local note = "可能是变格 / 变位形式，或不在高考词表里"
    g:text(x + cw // 2, y + h - 96, note, {
      font = pick_line(note, cw - 2 * S.lg, L.mini), align = "center", valign = "middle",
    })
    action(g, "pick_close", x + S.lg, y + h - 72, cw - 2 * S.lg, 56, "知道了", true)
    nav("pick_close")
    return
  end

  -- 俄语：大字居中（让开顶部那行「查词」标签和关闭键）
  local top0 = y + 62
  local ru = it.russian or ST.pick_word or ""
  g:text_box(x + S.lg, top0 + 6, cw - 2 * S.lg, 62, ru, {
    font = pick_font(ru, cw - 2 * S.lg - 20, 62, { 36, 30, 26, 22 }, 2),
    align = "center", valign = "middle", wrap = "word", overflow = "ellipsis",
  })

  -- 词性 / 册 / 课次一行
  local meta = {}
  if it.pos and it.pos ~= "" then meta[#meta + 1] = it.pos end
  if ST.pick_book then meta[#meta + 1] = BOOK_NAME[ST.pick_book] end
  if it.lesson then meta[#meta + 1] = "第 " .. tostring(math.floor(it.lesson)) .. " 课" end
  local mline = table.concat(meta, " · ")
  if mline ~= "" then
    g:text(x + cw // 2, top0 + 76, mline, {
      font = pick_line(mline, cw - 2 * S.lg, L.mini), align = "center", valign = "middle",
    })
  end

  g:rect(x + S.lg, top0 + 92, cw - 2 * S.lg, 1, { fill = true })

  -- 中文释义
  local zh = it.chinese or ""
  g:text(x + S.lg, top0 + 112, "中文", { font = font(16), valign = "middle" })
  g:text_box(x + S.lg, top0 + 126, cw - 2 * S.lg, 56, zh, {
    font = pick_font(zh, cw - 2 * S.lg, 56, { 28, 24, 22, 20 }, 3),
    wrap = "word", line_gap = 3, overflow = "ellipsis",
  })

  -- 用法 / 变格变位 / 例句：按剩余高度均分，每块最多两行
  local y0 = top0 + 176
  local y1 = y + h - 88
  local secs = {}
  if it.usageNotes and it.usageNotes ~= "" then
    secs[#secs + 1] = { label = "用法", text = it.usageNotes }
  end
  if it.formsNote and it.formsNote ~= "" then
    secs[#secs + 1] = { label = "变格 / 变位", text = it.formsNote }
  end
  -- 例句在上面的原句里已经能读到，这里不再重复，把高度留给用法和变格
  if #secs == 0 and it.exampleRu and it.exampleRu ~= "" then
    secs[#secs + 1] = { label = "例句", text = it.exampleRu }
  end
  if #secs > 0 then
    draw_sections(g, x + S.lg, cw - 2 * S.lg, y0, y1, secs)
  end

  -- 底部：加入 / 移出生词库 + 打开整张卡
  local by = y + h - 72
  local bw = (cw - 2 * S.lg - S.sm) // 2
  if pick_in_unk() then
    action(g, "pick_unmark", x + S.lg, by, bw, 56, "移出生词库", false)
  else
    action(g, "pick_mark", x + S.lg, by, bw, 56, "加入生词库", true)
  end
  action(g, "pick_open", x + S.lg + bw + S.sm, by, bw, 56, "整张卡", false)
  nav("pick_mark", "pick_unmark", "pick_open")
end

local function draw_error(g)
  draw_header(g, "词库读取失败", nil, nil)
  local msg = "找不到或读不了 " .. tostring(load_err)
    .. "。请重新安装应用后再打开，按返回键退出。"
  g:text_box(CX, 220, CW, 240, msg, {
    font = pick_font(msg, CW, 240, L.body, 6), align = "center", wrap = "word", line_gap = 6,
  })
end

-- 当前时刻：跟着系统设置走 12 / 24 小时制
local function clock_text(ctx)
  local t = ctx.clock:now()
  if not t or not t.valid then return "" end
  if t.hour12 then
    local h12 = (t.hour % 12)
    if h12 == 0 then h12 = 12 end
    local half = (t.hour < 12) and "上午" or "下午"
    return string.format("%s %d:%02d", half, h12, t.minute)
  end
  return string.format("%02d:%02d", t.hour, t.minute)
end

local function draw_watermark(g)
  local y = status_y()
  local f = font(S.status_px)
  -- 时间在左下角
  local tm = clock_text(ctx_ref)
  if tm ~= "" then
    g:text(CX, y, tm, { font = f, valign = "middle" })
  end
  -- 水印在右下角，和圆点、时间同一行
  g:text(W - CX, y, S.mark, { font = f, align = "right", valign = "middle" })
end

-- 无触摸设备的底部按键提示栏
-- 底部按键提示栏用到的字，和焦点、热区表一起放在一张界面表里
local function key_tab(g, x, a, b)
  local y, w, h = H - 42, 184, 42
  local f = font(24)
  g:rect(x, y, w, h, { radius = 8, line_width = 2 })
  g:rect(x, H - 8, w, 8, { fill = true, color = 0 })
  g:rect(x, H - 10, 2, 10, { fill = true })
  g:rect(x + w - 2, H - 10, 2, 10, { fill = true })
  g:rect(x + 91, y + 12, 1, 18, { fill = true })
  g:text(x + 46, y + 21, a, { font = f, align = "center", valign = "middle" })
  g:text(x + 138, y + 21, b, { font = f, align = "center", valign = "middle" })
end

local function key_hints(ctx, g)
  if POINTER then return end
  local k = ctx.input.keys or {}
  key_tab(g, 40, S.key_label.back, k.ok and S.key_label.ok or "")
  if k.left or k.right then
    key_tab(g, W - 224, k.left and S.key_label.left or "", k.right and S.key_label.right or "")
  end
end

ST.schedule_minute = function(ctx)
  if ST.clock_timer then ST.clock_timer:cancel() end
  local t = ctx.clock:now()
  local wait = (t and t.valid) and ((60 - t.second) * 1000) or 60000
  if wait < 1000 then wait = 1000 end
  ST.clock_timer = ctx:after(wait, function(c)
    c:invalidate()
    ST.schedule_minute(c)
  end)
end

local function draw_frame(ctx, g)
  -- 这一帧要用新字号时，先把字体开好再画；否则一个没预热过的字号会在
  -- 绘制中途从存储卡读字体，很容易把 on_draw 拖过时限
  if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
  -- 兜底：不在单词本页时不允许还留着停靠键盘
  if WB.ed and screen ~= "wordbook" then wb_end_edit() end
  ctx_ref = ctx
  W, H = ctx.screen.width, ctx.screen.height
  CW = math.min(W - 2 * S.margin, 560)
  CX = (W - CW) // 2
  POINTER = ctx.input.pointer and true or false

  local key = screen .. (ST.flipped and "1" or "0") .. ctx.state.mode
    .. tostring(ctx.state.qpos) .. tostring(POINTER) .. tostring(focus_g) .. tostring(focus_i)
    .. tostring(ST.unk_i) .. tostring(ST.tmp_goal) .. tostring(ST.unk_page) .. tostring(ctx.state.recall)
    .. tostring(ctx.state.done)
    .. tostring(ctx.state.goal) .. tostring(ST.set_page) .. tostring(ctx.state.front)
    .. tostring(ctx.state.days_total) .. tostring(ctx.state.streak)
    .. tostring(ctx.state.met_last) .. tostring(goal_flash) .. tostring(flash_msg)
    .. tostring(ST.unk_tab) .. tostring(ST.cold_active)
    .. tostring(ST.confirm_kind) .. tostring(ST.confirm_i)
    .. tostring(ST.unk_mode) .. tostring(ctx.state.seen_n)
    .. tostring(WB.book) .. tostring(WB.page) .. tostring(WB.query)
    .. tostring(WB.lf) .. tostring(WB.lt) .. tostring(WB.tlf) .. tostring(WB.tlt)
    .. tostring(WB.tbook) .. tostring(WB.lf) .. tostring(WB.lt)
    .. tostring(WB.sel and WB.sel[1]) .. tostring(WB.sel and WB.sel[2])
    .. tostring(WB.ci) .. tostring(WB.cpage) .. tostring(WB.ed ~= nil)
    .. tostring(ST.pick_word) .. tostring(ST.pick_none)
    .. tostring(ST.pick_idx) .. tostring(ST.pick_book)
  if key ~= draw_key then
    draw_key = key
    if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
  end
  if (ST.confirm_kind or ST.pick_word) and ctx.budget and ctx.budget.extend then
    ctx.budget:extend()
  end

  BTN = {}
  NAV = {}
  PICKW = {}
  pick_seq = 0
  g:clear()

  if screen == "error" then
    draw_error(g)
  elseif screen == "loading" then
    draw_loading(ctx, g)
    -- 载入页已经画出来了：现在才去读数据。这样首帧不会被读盘拖住。
    if not LOAD.started then
      LOAD.started = true
      ctx:after(30, LOAD.run)
    end
  elseif screen == "menu" then
    draw_settings(g, ctx.state.mode == "word")
  elseif screen == "lesson" then
    draw_lesson(g)
  elseif screen == "wordbook" then
    draw_wordbook(g)
  elseif screen == "wbrange" then
    draw_wbrange(g)
  elseif screen == "wcard" then
    draw_wcard(g)
  elseif screen == "unknown" then
    draw_unknown(g)
  elseif screen == "goal" then
    draw_goal(g)
  elseif screen == "unkcard" then
    draw_unkcard(g)
  elseif screen == "feedback" then
    draw_feedback(g)
  elseif screen == "done" then
    draw_done(g)
  else
    CR.draw_card(g)
  end

  if ST.pick_word then
    draw_pick(g)
    -- 角落的时间和右下角小字照旧保留，但先给它们铺一条干净的纸色底：
    -- 直接画在网点上会看不清
    if POINTER then
      local sy = status_y()
      local sf = font(S.status_px)
      g:rect(0, sy - sf.line_height // 2 - 2, W, sf.line_height + 4,
        { fill = true, color = 0 })
      draw_watermark(g)
    end
    return
  end

  if POINTER then draw_watermark(g) end
  draw_confirm(g)
  key_hints(ctx, g)
end

-- 一层保险：某一页画错了也不让整个应用被强退，改为画一页提示
function on_draw(ctx, g)
  local ok, err = pcall(draw_frame, ctx, g)
  if ok then return end
  ctx.log:error("draw: " .. tostring(err))
  -- 清掉半成品，按钮表也清掉，免得点按落到不存在的控件上
  BTN, NAV, PICKW = {}, {}, {}
  ST.confirm_kind, ST.pick_word = nil, nil
  if screen ~= "card" and screen ~= "done" then screen = "menu" end
  pcall(function()
    g:clear()
    g:text(W // 2, H // 3, "这一页出了点问题", {
      font = font(26), align = "center", valign = "middle",
    })
    g:text(W // 2, H // 3 + 40, POINTER and "点屏幕继续" or "按任意键继续", {
      font = font(20), align = "center", valign = "middle",
    })
  end)
end

-- ------------------------------------------------------------------
-- 动作
-- ------------------------------------------------------------------

local function handle_action(ctx, id)
  local s = ctx.state
  if not id then return false end

  if id == "menu" then
    if ST.cold_active then
      ST.cold_active = false
      s.cold = nil
      save_prog(ctx, s.mode)
      ctx:save_state()
    end
    screen = "menu"
    return true
  elseif id == "menu_back" then
    ST.flipped = false
    screen = (#queue > 0) and "card" or "done"
    return true
  elseif id == "mode_word" then
    enter_settings(ctx, "word")
    return true
  elseif id == "mode_ctx" then
    enter_settings(ctx, "ctx")
    return true
  elseif id:match("^newcap_%d+$") then
    s.new_cap = tonumber(id:match("^newcap_(%d+)$")) or 10
    ctx:save_state()
    return true
  elseif id:match("^gcap_%d+$") then
    s.group_cap = tonumber(id:match("^gcap_(%d+)$")) or 0
    ctx:save_state()
    return true
  elseif id == "front_ru" or id == "front_zh" then
    s.front = (id == "front_zh") and "zh" or "ru"
    ST.flipped = false
    ctx:save_state()
    return true
  elseif id == "unknown_list" then
    ST.unk_page = 1
    ST.unk_mode = s.mode
    screen = "wordbook"
    WB.dirty = true
    return true
  elseif id == "goal" then
    ST.tmp_goal = clamp(s.goal or K.daily_goal, 5, 200)
    screen = "goal"
    return true
  elseif id == "goal_plus" then
    ST.tmp_goal = clamp(ST.tmp_goal + 5, 5, 200)
    return true
  elseif id == "goal_minus" then
    ST.tmp_goal = clamp(ST.tmp_goal - 5, 5, 200)
    return true
  elseif id == "goal_ok" then
    s.goal = ST.tmp_goal
    queue = {}
    s.qpos = 1
    s.qlen = 0
    s.all_done = false
    ctx:save_state()
    screen = "menu"
    return true
  elseif id == "goal_cancel" or id == "goal_back" then
    screen = "menu"
    return true
  elseif id == "recall_on" or id == "recall_off" then
    s.recall = (id == "recall_on")
    queue = {}
    s.qpos = 1
    s.qlen = 0
    s.all_done = false
    ctx:save_state()
    return true
  elseif id == "unkcard_back" then
    ST.flipped = false
    screen = "unknown"
    return true
  elseif id == "u_known" or id == "u_unknown" or id == "u_fuzzy" then
    if ST.unk_i then
      local ok = (id == "u_known")
      local fz = (id == "u_fuzzy")
      record_answer(ctx, ST.unk_i, ok, nil, nil, fz)
      local first = mark_seen(ctx, s.mode, ST.unk_i)
      if ok and first then s.known = (s.known or 0) + 1 end
      mark_goal(ctx)
      save_prog(ctx, s.mode)
      -- 答「认识」的回到列表，其它两档留在卡上多看一遍
      if ok then
        ST.flipped = false
        screen = "unknown"
      else
        ST.flipped = true
      end
    end
    return true
  elseif id == "scope_book" or id == "scope_all" then
    s.scope = (id == "scope_all") and "all" or "book"
    queue = {}
    s.qpos = 1
    s.qlen = 0
    s.all_done = false
    return true
  elseif id == "order_lesson" or id == "order_alpha" or id == "order_random" then
    local o = id:sub(7)
    if s.mode == "word" then s.order = o else s.ctx_order = o end
    queue = {}
    s.qpos = 1
    s.qlen = 0
    s.all_done = false
    return true
  elseif id == "lesson" then
    if s.mode == "word" and s.scope == "book" then
      local mx = max_lesson()
      ST.tmp_lf = clamp(s.lf or 1, 1, mx)
      ST.tmp_lt = clamp(s.lt or mx, 1, mx)
      if ST.tmp_lf > ST.tmp_lt then ST.tmp_lf, ST.tmp_lt = 1, mx end
      screen = "lesson"
    end
    return true
  elseif id == "lf_minus" or id == "lf_plus" or id == "lt_minus" or id == "lt_plus" then
    local mx = max_lesson()
    if id == "lf_minus" then
      ST.tmp_lf = clamp(ST.tmp_lf - 1, 1, mx)
      if ST.tmp_lf > ST.tmp_lt then ST.tmp_lt = ST.tmp_lf end
    elseif id == "lf_plus" then
      ST.tmp_lf = clamp(ST.tmp_lf + 1, 1, mx)
      if ST.tmp_lf > ST.tmp_lt then ST.tmp_lt = ST.tmp_lf end
    elseif id == "lt_minus" then
      ST.tmp_lt = clamp(ST.tmp_lt - 1, 1, mx)
      if ST.tmp_lt < ST.tmp_lf then ST.tmp_lf = ST.tmp_lt end
    else
      ST.tmp_lt = clamp(ST.tmp_lt + 1, 1, mx)
      if ST.tmp_lt < ST.tmp_lf then ST.tmp_lf = ST.tmp_lt end
    end
    return true
  elseif id == "lesson_all" then
    ST.tmp_lf, ST.tmp_lt = 1, max_lesson()
    return true
  elseif id == "lesson_ok" then
    s.lf, s.lt = ST.tmp_lf, ST.tmp_lt
    s.new_at = 1
    queue = {}
    s.qpos = 1
    s.qlen = 0
    screen = "menu"
    return true
  elseif id == "lesson_cancel" or id == "lesson_back" then
    screen = "menu"
    return true
  elseif id == "unknown_list" then
    screen = "unknown"
    return true
  elseif id == "feedback" then
    screen = "feedback"
    return true
  elseif id == "wb_tab_unk" then
    ST.unk_page = 1
    ST.unk_mode = s.mode
    screen = "unknown"
    return true
  elseif id == "wb_tab_dict" then
    screen = "wordbook"
    WB.dirty = true
    return true
  elseif id == "wb_back" or id == "wbr_back" or id == "wc_back" then
    screen = "menu"
    return true
  elseif id == "wb_range" then
    WB.tbook = WB.book
    wb_load(ctx, WB.book)
    local mx = wb_max_lesson()
    local lf = clamp(WB.lf or 1, 1, mx)
    local lt = clamp(WB.lt or mx, 1, mx)
    -- 把上次存的区间换成这一册的勾选；整册就是全不勾
    WB.sel = {}
    if not (lf <= 1 and lt >= mx) then
      for n = lf, math.min(lt, mx) do WB.sel[n] = true end
    end
    screen = "wbrange"
    return true
  elseif id == "wb_range_all" then
    local any = false
    for _ in pairs(WB.sel or {}) do any = true break end
    if any then
      WB.sel = {}
    else
      local mx = wb_max_lesson()
      for n = 1, mx do WB.sel[n] = true end
    end
    return true
  elseif id:match("^wb_les_%d+$") then
    -- 点一课就选一课，再点一次取消，互不影响
    local n = tonumber(id:match("^wb_les_(%d+)$")) or 1
    if WB.sel[n] then WB.sel[n] = nil else WB.sel[n] = true end
    return true
  elseif id == "wb_range_cancel" or id == "wbr_back" then
    screen = "wordbook"
    return true
  elseif id == "wb_range_ok" then
    local mx = wb_max_lesson()
    local n_sel, lo, hi = 0, 99, 0
    for n = 1, mx do
      if WB.sel[n] then
        n_sel = n_sel + 1
        if n < lo then lo = n end
        if n > hi then hi = n end
      end
    end
    local changed = (WB.tbook ~= WB.book)
    WB.book = WB.tbook
    if changed then WB.key, WB.words = nil, nil end
    if n_sel == 0 then
      WB.lf, WB.lt = 1, 999          -- 整册
    else
      WB.lf, WB.lt = lo, hi          -- 存最小包住的范围，勾选本身在 WB.sel 里
    end
    s.wb_book, s.wb_lf, s.wb_lt = WB.book, WB.lf, WB.lt
    -- 勾选存成一行短清单，重启后照原样恢复
    local parts = {}
    for n = 1, mx do
      if WB.sel[n] then parts[#parts + 1] = tostring(n) end
    end
    s.wb_sel, s.wb_sel_book = table.concat(parts, ","), WB.book
    WB.dirty = true
    ctx:save_state()
    screen = "wordbook"
    return true
  elseif id:match("^wb_lf_") or id:match("^wb_lt_") then
    local mx = wb_max_lesson()
    WB.anchor = nil
    if id == "wb_lf_minus" then
      WB.tlf = clamp(WB.tlf - 1, 1, mx)
      if WB.tlf > WB.tlt then WB.tlt = WB.tlf end
    elseif id == "wb_lf_plus" then
      WB.tlf = clamp(WB.tlf + 1, 1, mx)
      if WB.tlf > WB.tlt then WB.tlt = WB.tlf end
    elseif id == "wb_lt_minus" then
      WB.tlt = clamp(WB.tlt - 1, 1, mx)
      if WB.tlt < WB.tlf then WB.tlf = WB.tlt end
    else
      WB.tlt = clamp(WB.tlt + 1, 1, mx)
      if WB.tlt < WB.tlf then WB.tlf = WB.tlt end
    end
    return true
  elseif id:match("^wb_book_%d+$") then
    local nb = clamp(tonumber(id:match("^wb_book_(%d+)$")) or 1, 1, NBOOK)
    if nb ~= WB.tbook then
      WB.tbook = nb
      WB.key = nil
      WB.words = nil
      WB.sel = {}
      wb_load(ctx, nb)
      wb_max_lesson()
    end
    return true
  elseif id == "pick_close" then
    pick_close()
    return true
  elseif id == "pick_mark" or id == "pick_unmark" then
    local it, b, i, n = ST.pick_entry, ST.pick_book, ST.pick_idx, ST.pick_total
    if it and b and i and n then
      local s2 = ctx.state
      local want = (id == "pick_mark") and "1" or "0"
      unk_put(s2, "word", b, i, want, n)
      -- 「全部 6 本」模式下生词表是拼起来的一份，一起改掉
      if pool_active and type(pool_off_chars) == "table" and s2.scope == "all" then
        local off = pool_off_chars[b] or 0
        local v = unk_pool or ""
        local gi = off + i
        if gi >= 1 and gi <= #v then
          unk_pool = v:sub(1, gi - 1) .. want .. v:sub(gi + 1)
          pool_dirty[b] = true
        end
      end
      ctx:save_state()
    end
    return true
  elseif id == "pick_open" then
    local it, b, i = ST.pick_entry, ST.pick_book, ST.pick_idx
    if it and b and i then
      -- 跳到这张词的详情页，看上例句的全文
      WB.tbook = b
      if WB.book ~= b then
        WB.book = b
        wb_load(ctx, b)
        wb_max_lesson()
      end
      WB.ci = i
      WB.cpage = 1
      WB.cex = nil
      if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
      wb_load_ex(ctx, b)
      local key = norm_ru(headword(it.russian or ""))
      WB.cex = WB.ex and WB.ex[key] or nil
      pick_close()
      screen = "wcard"
    end
    return true
  elseif id == "wb_search" then
    wb_start_search(ctx)
    return true
  elseif id == "wb_clear" then
    WB.query = ""
    WB.dirty = true
    if WB.ed then WB.ed:set_text("") end
    return true
  elseif id == "wb_prev" then
    if WB.page > 1 then WB.page = WB.page - 1 end
    return true
  elseif id == "wb_next" then
    WB.page = WB.page + 1
    return true
  elseif id == "wc_p1" or id == "wc_p2" then
    WB.cpage = (id == "wc_p2") and 2 or 1
    return true
  elseif id:match("^wb_row_%d+$") then
    WB.ci = tonumber(id:match("^wb_row_(%d+)$"))
    WB.cpage = 1
    WB.cex = nil
    -- 例句按需读同册语境表
    if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
    wb_load_ex(ctx, WB.book)
    local it = WB.words and WB.words[WB.ci]
    if it and type(WB.ex) == "table" then
      WB.cex = WB.ex[norm_ru(headword(it.russian or ""))]
    end
    screen = "wcard"
    return true
  elseif id == "feedback_close" or id == "fb_back" or id == "unk_close" or id == "unk_back" then
    screen = "wordbook"
    return true
  elseif id == "unk_prev" then
    ST.unk_page = math.max(1, ST.unk_page - 1)
    return true
  elseif id == "unk_next" then
    ST.unk_page = ST.unk_page + 1
    return true
  elseif id == "start" or id == "again" then
    local need = (#queue == 0) or ((s.qpos or 1) > #queue)
    if s.scope == "all" then
      if not pool_active then
        -- 从生词本回来时词池可能已被释放，重新读入交给载入器
        LOAD.busy = true
        screen = "loading"
        ctx:after(1, LOAD.run)
        return true
      end
      if need then build_queue(ctx) end
      s.all_done = (#queue == 0)
    else
      if need then build_queue(ctx) end
    end
    ST.flipped = false
    screen = load_err and "error" or ((#queue > 0) and "card" or "done")
    return true
  elseif id == "known" then
    answer(ctx, true)
    return true
  elseif id == "fuzzy" then
    answer(ctx, false, true)
    return true
  elseif id == "unknown" then
    answer(ctx, false)
    return true
  end

  if id == "unk_tab_fixed" then
    ST.unk_tab = 2
    ST.unk_page = 1
    return true
  elseif id == "cold_start" then
    local mode = ST.unk_mode or s.mode
    if mode ~= s.mode then
      -- 生词本里切过板块后，装的是另一类数据，先换回来
      if ctx.budget and ctx.budget.extend then ctx.budget:extend() end
      save_prog(ctx, s.mode)
      pool_active = false
      s.mode = mode
      s.new_at = 1
      if s.scope == "all" then
        LOAD.busy = true
        screen = "loading"
        ctx:after(1, LOAD.run)
        return true
      end
      if mode == "word" then load_words(ctx, s.book) else load_ctxs(ctx, s.book) end
      load_prog(ctx, mode, s.book)
      unk_get(s, mode, s.book, (mode == "word") and #words or #ctxs)
    end
    local cnt = build_cold(ctx, mode)
    if cnt > 0 then
      ST.cold_active = true
      s.cold = true
      ST.flipped = false
      screen = "card"
      ctx:save_state()
    end
    return true
  end
  if id == "unk_tab_word" or id == "unk_tab_ctx" then
    local want = (id == "unk_tab_word") and "word" or "ctx"
    ST.unk_tab = 1
    if want ~= ST.unk_mode then
      ST.unk_mode = want
      ST.unk_page = 1
      -- 生词本要能读另一板块的标记，切到那一册数据
      save_prog(ctx, s.mode)
      pool_active = false
      s.mode = want
      s.new_at = 1
      if s.scope == "all" then
        LOAD.busy = true
        screen = "loading"
        ctx:after(1, LOAD.run)
        return true
      end
      if want == "word" then load_words(ctx, s.book) else load_ctxs(ctx, s.book) end
      load_prog(ctx, want, s.book)
      unk_get(s, want, s.book, (want == "word") and #words or #ctxs)
      if want == "word" then
        local mx = max_lesson()
        s.lf = clamp(s.lf or 1, 1, mx)
        s.lt = clamp(s.lt or mx, 1, mx)
        if s.lf > s.lt then s.lf, s.lt = 1, mx end
      end
      queue = {}
      s.qpos = 1
      s.qlen = 0
    end
    return true
  end
  local pg = id:match("^page_(%d+)$")
  if pg then
    ST.set_page = clamp(tonumber(pg), 1, S.pages)
    focus_g, focus_i = 1, 1
    return true
  end
  if id == "confirm_no" then
    ST.confirm_kind, ST.confirm_i = nil, nil
    return true
  elseif id == "confirm_yes" then
    local kind = ST.confirm_kind
    ST.confirm_kind = nil
    if kind == "del" and ST.confirm_i then
      local mode = ST.unk_mode or s.mode
      local n = (mode == "word") and #words or #ctxs
      -- 从生词本移除：清掉「不熟」标记，也不留在「已巩固」里
      if pool_active and mode == s.mode then
        local v = unk_pool or ""
        unk_pool = v:sub(1, ST.confirm_i - 1) .. "0" .. v:sub(ST.confirm_i + 1)
        pool_dirty[s.book] = true
      else
        unk_set(s, mode, s.book, ST.confirm_i, "0")
      end
      if pool_active and mode == s.mode and words[ST.confirm_i] and words[ST.confirm_i].book then
        set_fixed(ctx, mode, words[ST.confirm_i].book, ST.confirm_i, "0")
      else
        set_fixed(ctx, mode, s.book, ST.confirm_i, "0")
      end
      save_prog(ctx, mode)
      ctx:save_state()
      -- 列表变短了，页码回退一页
      if ST.unk_page > 1 then ST.unk_page = ST.unk_page - 1 end
    elseif kind == "reset" then
      -- 今天的任务清零：今日张数、今天过过的卡、以及今天达成目标的记录
      s.seen = {}
      s.seen_n = 0
      s.done = 0
      s.known = 0
      s.new_n = 0
      if s.met_day == today() then
        s.met_day = nil
        if (s.days_total or 0) > 0 then s.days_total = s.days_total - 1 end
        if s.met_last == today() then
          s.met_last = nil
          if (s.streak or 0) > 0 then s.streak = s.streak - 1 end
        end
      end
      ctx:save_state()
    end
    ST.confirm_i = nil
    return true
  elseif id == "reset_today" then
    ST.confirm_kind, ST.confirm_i = "reset", nil
    return true
  end
  local rowi = id:match("^unk_row_(%d+)$")
  if rowi then
    ST.unk_i = tonumber(rowi)
    ST.flipped = false
    screen = "unkcard"
    return true
  end
  local gv = id:match("^goal_set_(%d+)$")
  if gv then
    ST.tmp_goal = clamp(tonumber(gv), 5, 200)
    return true
  end

  local b = id:match("^book_(%d)$")
  if b then
    switch_book(ctx, tonumber(b))
    screen = "menu"
    return true
  end
  return false
end

-- 方向键焦点：上下换组，左右换项，确定键执行
-- 设置页：上下键在页内翻页，左右键在当前页的选项之间移动
local function settings_key(ctx, key)
  if key == "up" or key == "down" then
    ST.set_page = ST.set_page + (key == "down" and 1 or -1)
    if ST.set_page > S.pages then ST.set_page = 1 end
    if ST.set_page < 1 then ST.set_page = S.pages end
    focus_g, focus_i = 1, 1
    ctx:invalidate()
    return true
  end
  if key == "left" or key == "right" then
    if #NAV == 0 then return true end
    local grp = NAV[1]
    focus_i = focus_i + (key == "right" and 1 or -1)
    if focus_i > #grp then focus_i = 1 end
    if focus_i < 1 then focus_i = #grp end
    focus_g = 1
    ctx:invalidate()
    return true
  end
  if key == "ok" then
    if #NAV == 0 then return true end
    local id = NAV[1][focus_i]
    if not id then return true end
    local old = screen
    if handle_action(ctx, id) then
      if screen ~= old then focus_g, focus_i = 1, 1 end
      ctx:invalidate()
    end
    return true
  end
  return false
end

local function key_nav(ctx, key)
  if #NAV == 0 then return false end
  focus_g = clamp(focus_g, 1, #NAV)
  local grp = NAV[focus_g]
  focus_i = clamp(focus_i, 1, math.max(1, #grp))

  if key == "ok" then
    local id = grp[focus_i]
    if not id then return false end
    local old = screen
    if handle_action(ctx, id) then
      if screen ~= old then focus_g, focus_i = 1, 1 end
      ctx:invalidate()
      return true
    end
    return false
  elseif key == "up" then
    focus_g = focus_g - 1
    if focus_g < 1 then focus_g = #NAV end
  elseif key == "down" then
    focus_g = focus_g + 1
    if focus_g > #NAV then focus_g = 1 end
  elseif key == "left" then
    focus_i = focus_i - 1
    if focus_i < 1 then focus_i = #grp end
  elseif key == "right" then
    focus_i = focus_i + 1
    if focus_i > #grp then focus_i = 1 end
  else
    return false
  end

  local g2 = NAV[clamp(focus_g, 1, #NAV)]
  focus_i = clamp(focus_i, 1, math.max(1, #g2))
  ctx:invalidate()
  return true
end

local function card_key(ctx, key)
  if key == "ok" then
    ST.flipped = not ST.flipped
    ctx:invalidate()
    return true
  elseif key == "left" then
    if ST.flipped then answer(ctx, false) else prev_card(ctx) end
    return true
  elseif key == "right" then
    if ST.flipped then answer(ctx, true) else next_card(ctx) end
    return true
  elseif key == "up" then
    prev_card(ctx)
    return true
  elseif key == "down" then
    next_card(ctx)
    return true
  end
  return false
end

local function key_back(ctx)
  if screen == "error" then return false end
  if screen == "done" then
    if #queue > 0 and (ctx.state.qpos or 1) <= #queue then
      screen = "card"
      ST.flipped = false
      ctx:invalidate()
      return true
    end
    return false
  end
  if screen == "unkcard" then
    ST.flipped = false
    screen = "unknown"
    ctx:invalidate()
    return true
  end
  if screen == "wcard" then
    screen = "wordbook"
    ctx:invalidate()
    return true
  end
  if screen == "wbrange" then
    screen = "wordbook"
    ctx:invalidate()
    return true
  end
  if screen == "wordbook" then
    if WB.ed then
      WB.ed:close()
      WB.ed = nil
      ctx:invalidate()
      return true
    end
    screen = "menu"
    ctx:invalidate()
    return true
  end
  if screen == "unknown" then
    screen = "wordbook"
    ctx:invalidate()
    return true
  end
  if screen == "goal" or screen == "lesson" or screen == "feedback" then
    screen = "menu"
    ctx:invalidate()
    return true
  end
  if screen == "menu" then
    if #queue > 0 and not ctx.state.all_done and (ctx.state.qpos or 1) <= #queue then
      screen = "card"
      ST.flipped = false
      ctx:invalidate()
      return true
    end
    return false
  end
  if screen == "card" then
    if ST.flipped then
      ST.flipped = false
      ctx:invalidate()
      return true
    end
    if ST.cold_active then
      ST.cold_active = false
      ctx.state.cold = nil
      screen = "unknown"
      ctx:invalidate()
      return true
    end
    screen = "menu"
    ctx:invalidate()
    return true
  end
  return false
end

function input_frame(ctx, ev)
  ctx_ref = ctx
  POINTER = ctx.input.pointer and true or false
  -- 载入中：不接任何操作，连返回键也不退，等把词库读完
  if LOAD.busy then
    if ev.type == "key" and ev.key == "back" and ev.phase == "up" then return false end
    return true
  end

  if ev.type == "pointer" then
    if ev.phase ~= "up" then return true end
    local gx = ev.gesture
    if ST.confirm_kind then
      -- 弹层开着时只认弹层上的按钮
      if gx == "tap" or gx == "double_tap" or gx == "long" then
        local id = hit(ev.x, ev.y)
        if id == "confirm_yes" or id == "confirm_no" then
          handle_action(ctx, id)
          ctx:invalidate()
        end
        return true
      end
      return true
    end

    if gx == "long" then
      -- 长按例句里的一个词：荧光笔高亮它，并弹出这个词的词条
      if not ST.confirm_kind then
        local id = hit(ev.x, ev.y)
        if id and PICKW[id] then
          pick_open(ctx, PICKW[id])
          return true
        end
      end
      -- 长按生词本里的一行：问是否删除这个词
      if screen == "unknown" then
        local id = hit(ev.x, ev.y)
        local rowi = id and id:match("^unk_row_(%d+)$")
        if rowi then
          ST.confirm_kind, ST.confirm_i = "del", tonumber(rowi)
          ctx:invalidate()
          return true
        end
      end
      return true
    end

    if gx == "tap" or gx == "double_tap" then
      if ST.pick_word then
        local id = hit(ev.x, ev.y)
        if id then handle_action(ctx, id); ctx:invalidate() end
        return true
      end
      local id = hit(ev.x, ev.y)
      if id then
        local old = screen
        local handled = handle_action(ctx, id)
        if handled then
          if screen ~= old then
            focus_g, focus_i = 1, 1
            -- 换了页面就一定收掉停靠键盘，免得它的输入框留在别的页面上
            if screen ~= "wordbook" then wb_end_edit() end
          end
          ctx:invalidate()
        end
        return handled
      end
      if screen == "card" then
        ST.flipped = not ST.flipped
        ctx:invalidate()
        return true
      end
      return true
    elseif gx == "swipe_left" then
      if screen == "card" and not ST.flipped then
        next_card(ctx)
      elseif screen == "menu" then
        -- 左滑 = 下一页设置
        ST.set_page = (ST.set_page % S.pages) + 1
        focus_g, focus_i = 1, 1
        ctx:invalidate()
      end
      return true
    elseif gx == "swipe_right" then
      if screen == "card" then
        prev_card(ctx)
      elseif screen == "menu" then
        -- 右滑 = 上一页设置
        ST.set_page = ST.set_page - 1
        if ST.set_page < 1 then ST.set_page = S.pages end
        focus_g, focus_i = 1, 1
        ctx:invalidate()
      end
      return true
    end
    return true
  end

  if ev.type == "key" then
    if ev.key == "back" then
      if ev.phase ~= "up" then return true end
      if ST.pick_word then
        pick_close()
        ctx:invalidate()
        return true
      end
      if ST.confirm_kind then
        ST.confirm_kind, ST.confirm_i = nil, nil
        ctx:invalidate()
        return true
      end
      local old = screen
      local handled = key_back(ctx)
      if screen ~= old and screen ~= "wordbook" then wb_end_edit() end
      return handled
    end
    if ev.phase ~= "down" then return true end
    if ST.pick_word then
      if ev.key == "ok" or ev.key == "left" or ev.key == "right" or ev.key == "up" or ev.key == "down" then
    return key_nav(ctx, ev.key)
      end
      return true
    end
    if ST.confirm_kind then
      -- 弹层打开时：左右选按钮，确定执行
      if ev.key == "ok" then
        local id = NAV[1] and NAV[1][focus_i] or "confirm_no"
        handle_action(ctx, id)
        ctx:invalidate()
        return true
      end
      if ev.key == "left" or ev.key == "right" or ev.key == "up" or ev.key == "down" then
        focus_i = 1 + (focus_i % 2)
        ctx:invalidate()
        return true
      end
      return true
    end
    if screen == "card" then return card_key(ctx, ev.key) end
    if screen == "unkcard" then
      if ev.key == "ok" then
        ST.flipped = not ST.flipped
        ctx:invalidate()
        return true
      elseif ev.key == "up" or ev.key == "down" then
        -- 在生词本里换到下一条 / 上一条
        local mode = ctx.state.mode
        local arr = (mode == "word") and words or ctxs
        local v = pool_active and (unk_pool or "") or unk_get(ctx.state, mode, ctx.state.book, #arr)
        local list = {}
        for i = 1, #arr do if v:sub(i, i) == "1" then list[#list + 1] = i end end
        local at = 1
        for k = 1, #list do if list[k] == ST.unk_i then at = k end end
        local nk = clamp(at + (ev.key == "down" and 1 or -1), 1, math.max(1, #list))
        ST.unk_i = list[nk]
        ST.flipped = false
        ctx:invalidate()
        return true
      end
    end
    if screen == "error" then return false end
    if screen == "menu" then return settings_key(ctx, ev.key) end
    return key_nav(ctx, ev.key)
  end

  return false
end

-- 输入也兜一层：某个键处理里出了错，记录后当作已处理，不让应用直接退出
function on_input(ctx, ev)
  local ok, ret = pcall(input_frame, ctx, ev)
  if ok then return ret and true or false end
  ctx.log:error("input: " .. tostring(ret))
  return true
end
