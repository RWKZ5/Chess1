--[[
    Standalone Chess Analytical Engine for GitHub Raw
    Compatible with MoveAssist (grid, whiteTurn, ep, providedLegalMoves)
    Returns best legal move: { r1 = r1, c1 = c1, r2 = r2, c2 = c2, promo = promo, castle = castle }
]]

local Engine = {}

local PIECE_VALUES = {
	p = 100,
	n = 320,
	b = 335,
	r = 500,
	q = 920,
	k = 20000,
}

-- جداول أفضلية المربعات (من منظور الأبيض، ويُعكس للأسود)
local PAWN_PST = {
	{ 0,   0,   0,   0,   0,   0,   0,   0 },
	{ 5,  10,  10, -25, -25,  10,  10,   5 },
	{ 5,  -5, -10,   6,   6, -10,  -5,   5 },
	{ 0,   0,   4,  26,  26,   4,   0,   0 },
	{ 5,   6,  14,  30,  30,  14,   6,   5 },
	{ 12,  12,  20,  32,  32,  20,  12,  12 },
	{ 50,  50,  50,  50,  50,  50,  50,  50 },
	{ 0,   0,   0,   0,   0,   0,   0,   0 },
}

local KNIGHT_PST = {
	{ -50, -35, -25, -20, -20, -25, -35, -50 },
	{ -35, -12,  -2,   4,   4,  -2, -12, -35 },
	{ -20,   4,  16,  22,  22,  16,   4, -20 },
	{ -15,  10,  20,  28,  28,  20,  10, -15 },
	{ -15,   6,  20,  28,  28,  20,   6, -15 },
	{ -20,   2,  16,  22,  22,  16,   2, -20 },
	{ -35, -15,   0,   2,   2,   0, -15, -35 },
	{ -50, -40, -30, -25, -25, -30, -40, -50 },
}

local BISHOP_PST = {
	{ -20, -10, -10, -10, -10, -10, -10, -20 },
	{ -10,   8,   0,   0,   0,   0,   8, -10 },
	{ -10,  12,  14,  10,  10,  14,  12, -10 },
	{ -10,   0,  12,  16,  16,  12,   0, -10 },
	{ -10,   6,   6,  16,  16,   6,   6, -10 },
	{ -10,  10,  10,  10,  10,  10,  10, -10 },
	{ -10,   5,   0,   0,   0,   0,   5, -10 },
	{ -20, -10, -10, -10, -10, -10, -10, -20 },
}

local ROOK_PST = {
	{  0,   0,   0,   5,   5,   0,   0,   0 },
	{ -5,   0,   0,   0,   0,   0,   0,  -5 },
	{ -5,   0,   0,   0,   0,   0,   0,  -5 },
	{ -5,   0,   0,   0,   0,   0,   0,  -5 },
	{ -5,   0,   0,   0,   0,   0,   0,  -5 },
	{ -5,   0,   0,   0,   0,   0,   0,  -5 },
	{  8,  16,  16,  16,  16,  16,  16,   8 },
	{  0,   0,   4,   8,   8,   4,   0,   0 },
}

local QUEEN_PST = {
	{ -20, -10, -10,  -5,  -5, -10, -10, -20 },
	{ -10,   0,   0,   0,   0,   0,   0, -10 },
	{ -10,   0,   5,   5,   5,   5,   0, -10 },
	{  -5,   0,   5,   5,   5,   5,   0,  -5 },
	{   0,   0,   5,   5,   5,   5,   0,  -5 },
	{ -10,   5,   5,   5,   5,   5,   0, -10 },
	{ -10,   0,   5,   0,   0,   0,   0, -10 },
	{ -20, -10, -10,  -5,  -5, -10, -10, -20 },
}

local KING_MID_PST = {
	{ -30, -40, -40, -50, -50, -40, -40, -30 },
	{ -30, -40, -40, -50, -50, -40, -40, -30 },
	{ -30, -40, -40, -50, -50, -40, -40, -30 },
	{ -30, -40, -40, -50, -50, -40, -40, -30 },
	{ -20, -30, -30, -40, -40, -30, -30, -20 },
	{ -10, -20, -20, -20, -20, -20, -20, -10 },
	{  15,  15,  -5,  -5,  -5,  -5,  15,  15 },
	{  20,  30,  10,  -5,   0,  10,  30,  20 },
}

local function isWhite(p)
	return p ~= nil and p == string.upper(p)
end

local function inBounds(r, c)
	return r >= 1 and r <= 8 and c >= 1 and c <= 8
end

local function cloneGrid(g)
	local ng = table.create(8)
	for r = 1, 8 do
		ng[r] = table.clone(g[r] or {})
	end
	return ng
end

local function findKing(g, whiteTurn)
	local target = whiteTurn and "K" or "k"
	for r = 1, 8 do
		for c = 1, 8 do
			if g[r][c] == target then
				return r, c
			end
		end
	end
	return nil, nil
end

local function isSquareAttacked(g, tr, tc, byWhite)
	local pRow = tr - (byWhite and 1 or -1)
	local pChar = byWhite and "P" or "p"
	for _, dc in ipairs({ -1, 1 }) do
		local pc = tc + dc
		if inBounds(pRow, pc) and g[pRow][pc] == pChar then
			return true
		end
	end

	local kChar = byWhite and "N" or "n"
	for _, off in ipairs({
		{ -2, -1 }, { -2, 1 }, { -1, -2 }, { -1, 2 },
		{  1, -2 }, {  1, 2 }, {  2, -1 }, {  2, 1 },
	}) do
		local nr, nc = tr + off[1], tc + off[2]
		if inBounds(nr, nc) and g[nr][nc] == kChar then
			return true
		end
	end

	local kingChar = byWhite and "K" or "k"
	for dr = -1, 1 do
		for dc = -1, 1 do
			if not (dr == 0 and dc == 0) then
				local kr, kc = tr + dr, tc + dc
				if inBounds(kr, kc) and g[kr][kc] == kingChar then
					return true
				end
			end
		end
	end

	local bChar = byWhite and "B" or "b"
	local qChar = byWhite and "Q" or "q"
	for _, d in ipairs({ { 1, 1 }, { 1, -1 }, { -1, 1 }, { -1, -1 } }) do
		local rr, cc = tr + d[1], tc + d[2]
		while inBounds(rr, cc) do
			local pc = g[rr][cc]
			if pc then
				if pc == bChar or pc == qChar then
					return true
				end
				break
			end
			rr, cc = rr + d[1], cc + d[2]
		end
	end

	local rChar = byWhite and "R" or "r"
	for _, d in ipairs({ { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }) do
		local rr, cc = tr + d[1], tc + d[2]
		while inBounds(rr, cc) do
			local pc = g[rr][cc]
			if pc then
				if pc == rChar or pc == qChar then
					return true
				end
				break
			end
			rr, cc = rr + d[1], cc + d[2]
		end
	end

	return false
end

local function generatePseudoMoves(g, whiteTurn, ep)
	local moves = {}
	for r = 1, 8 do
		for c = 1, 8 do
			local p = g[r][c]
			if p and (isWhite(p) == whiteTurn) then
				local kind = string.lower(p)
				if kind == "p" then
					local dir = whiteTurn and 1 or -1
					local startRow = whiteTurn and 2 or 7
					local promoRow = whiteTurn and 8 or 1
					local nr = r + dir
					if inBounds(nr, c) and not g[nr][c] then
						table.insert(moves, {
							r1 = r, c1 = c, r2 = nr, c2 = c,
							promo = (nr == promoRow) and (whiteTurn and "Q" or "q") or nil,
						})
						local nr2 = r + dir * 2
						if r == startRow and not g[nr2][c] then
							table.insert(moves, { r1 = r, c1 = c, r2 = nr2, c2 = c })
						end
					end
					for _, dc in ipairs({ -1, 1 }) do
						local nc = c + dc
						if inBounds(nr, nc) then
							local target = g[nr][nc]
							if target and (isWhite(target) ~= whiteTurn) then
								table.insert(moves, {
									r1 = r, c1 = c, r2 = nr, c2 = nc,
									promo = (nr == promoRow) and (whiteTurn and "Q" or "q") or nil,
								})
							elseif ep and ep.r == nr and ep.c == nc then
								table.insert(moves, { r1 = r, c1 = c, r2 = nr, c2 = nc, epCapture = true })
							end
						end
					end
				elseif kind == "n" then
					for _, off in ipairs({
						{ -2, -1 }, { -2, 1 }, { -1, -2 }, { -1, 2 },
						{  1, -2 }, {  1, 2 }, {  2, -1 }, {  2, 1 },
					}) do
						local nr, nc = r + off[1], c + off[2]
						if inBounds(nr, nc) and (not g[nr][nc] or isWhite(g[nr][nc]) ~= whiteTurn) then
							table.insert(moves, { r1 = r, c1 = c, r2 = nr, c2 = nc })
						end
					end
				elseif kind == "k" then
					for dr = -1, 1 do
						for dc = -1, 1 do
							if not (dr == 0 and dc == 0) then
								local nr, nc = r + dr, c + dc
								if inBounds(nr, nc) and (not g[nr][nc] or isWhite(g[nr][nc]) ~= whiteTurn) then
									table.insert(moves, { r1 = r, c1 = c, r2 = nr, c2 = nc })
								end
							end
						end
					end
					local homeRow = whiteTurn and 1 or 8
					local kingChar = whiteTurn and "K" or "k"
					local rookChar = whiteTurn and "R" or "r"
					if r == homeRow and c == 5 and g[r][5] == kingChar and not isSquareAttacked(g, r, 5, not whiteTurn) then
						if g[r][8] == rookChar and not g[r][6] and not g[r][7]
							and not isSquareAttacked(g, r, 6, not whiteTurn) and not isSquareAttacked(g, r, 7, not whiteTurn) then
							table.insert(moves, { r1 = r, c1 = 5, r2 = r, c2 = 7, castle = "K" })
						end
						if g[r][1] == rookChar and not g[r][4] and not g[r][3] and not g[r][2]
							and not isSquareAttacked(g, r, 4, not whiteTurn) and not isSquareAttacked(g, r, 3, not whiteTurn) then
							table.insert(moves, { r1 = r, c1 = 5, r2 = r, c2 = 3, castle = "Q" })
						end
					end
				else
					local dirs = {}
					if kind == "b" or kind == "q" then
						table.insert(dirs, { 1, 1 })
						table.insert(dirs, { 1, -1 })
						table.insert(dirs, { -1, 1 })
						table.insert(dirs, { -1, -1 })
					end
					if kind == "r" or kind == "q" then
						table.insert(dirs, { 1, 0 })
						table.insert(dirs, { -1, 0 })
						table.insert(dirs, { 0, 1 })
						table.insert(dirs, { 0, -1 })
					end
					for _, d in ipairs(dirs) do
						local nr, nc = r + d[1], c + d[2]
						while inBounds(nr, nc) do
							if not g[nr][nc] then
								table.insert(moves, { r1 = r, c1 = c, r2 = nr, c2 = nc })
							else
								if isWhite(g[nr][nc]) ~= whiteTurn then
									table.insert(moves, { r1 = r, c1 = c, r2 = nr, c2 = nc })
								end
								break
							end
							nr, nc = nr + d[1], nc + d[2]
						end
					end
				end
			end
		end
	end

	table.sort(moves, function(a, b)
		local ta = a.epCapture and "p" or g[a.r2][a.c2]
		local tb = b.epCapture and "p" or g[b.r2][b.c2]
		local sa = (ta and ((PIECE_VALUES[string.lower(ta)] or 0) * 10) or 0) + (a.promo and 8000 or 0)
		local sb = (tb and ((PIECE_VALUES[string.lower(tb)] or 0) * 10) or 0) + (b.promo and 8000 or 0)
		return sa > sb
	end)

	return moves
end

local function applyMove(g, m, whiteTurn)
	local ng = cloneGrid(g)
	local piece = ng[m.r1][m.c1]
	ng[m.r1][m.c1] = nil
	ng[m.r2][m.c2] = m.promo or piece
	if m.epCapture then
		local capRow = whiteTurn and (m.r2 - 1) or (m.r2 + 1)
		if inBounds(capRow, m.c2) then
			ng[capRow][m.c2] = nil
		end
	elseif m.castle == "K" then
		ng[m.r1][6] = ng[m.r1][8]
		ng[m.r1][8] = nil
	elseif m.castle == "Q" then
		ng[m.r1][4] = ng[m.r1][1]
		ng[m.r1][1] = nil
	end
	local nextEp = (piece and string.lower(piece) == "p" and math.abs(m.r2 - m.r1) == 2)
		and { r = (m.r1 + m.r2) / 2, c = m.c2 } or nil
	return ng, nextEp
end

local function generateLegalMoves(g, whiteTurn, ep)
	local legal = {}
	for _, m in ipairs(generatePseudoMoves(g, whiteTurn, ep)) do
		local p = g[m.r1][m.c1]
		if p and (isWhite(p) == whiteTurn) then
			local ng = applyMove(g, m, whiteTurn)
			local kr, kc = findKing(ng, whiteTurn)
			if kr and not isSquareAttacked(ng, kr, kc, not whiteTurn) then
				table.insert(legal, m)
			end
		end
	end
	return legal
end

local function getPstValue(piece, r, c)
	local w = isWhite(piece)
	local kind = string.lower(piece)
	local rowIdx = w and (9 - r) or r
	local tbl
	if kind == "p" then tbl = PAWN_PST
	elseif kind == "n" then tbl = KNIGHT_PST
	elseif kind == "b" then tbl = BISHOP_PST
	elseif kind == "r" then tbl = ROOK_PST
	elseif kind == "q" then tbl = QUEEN_PST
	elseif kind == "k" then tbl = KING_MID_PST
	end
	if tbl and tbl[rowIdx] and tbl[rowIdx][c] then
		return tbl[rowIdx][c]
	end
	return 0
end

local function evaluateBoard(g)
	local score = 0
	for r = 1, 8 do
		for c = 1, 8 do
			local p = g[r][c]
			if p then
				local w = isWhite(p)
				local base = PIECE_VALUES[string.lower(p)] or 0
				local pst = getPstValue(p, r, c)
				local hangPenalty = 0
				if isSquareAttacked(g, r, c, not w) and not isSquareAttacked(g, r, c, w) then
					hangPenalty = math.floor(base * 0.45)
				end
				local total = base + pst - hangPenalty
				score = score + (w and total or -total)
			end
		end
	end
	return score
end

local function minimax(g, depth, alpha, beta, maximizingWhite, ep, deadline)
	if os.clock() >= deadline or depth <= 0 then
		return evaluateBoard(g)
	end
	local moves = generateLegalMoves(g, maximizingWhite, ep)
	if #moves == 0 then
		local kr, kc = findKing(g, maximizingWhite)
		if kr and isSquareAttacked(g, kr, kc, not maximizingWhite) then
			return maximizingWhite and (-999999 - depth * 1000) or (999999 + depth * 1000)
		end
		return 0
	end
	if maximizingWhite then
		local best = -math.huge
		for _, m in ipairs(moves) do
			local ng, nextEp = applyMove(g, m, true)
			local val = minimax(ng, depth - 1, alpha, beta, false, nextEp, deadline)
			if val > best then best = val end
			if best > alpha then alpha = best end
			if beta <= alpha or os.clock() >= deadline then break end
		end
		return best
	else
		local best = math.huge
		for _, m in ipairs(moves) do
			local ng, nextEp = applyMove(g, m, false)
			local val = minimax(ng, depth - 1, alpha, beta, true, nextEp, deadline)
			if val < best then best = val end
			if best < beta then beta = best end
			if beta <= alpha or os.clock() >= deadline then break end
		end
		return best
	end
end

function Engine.chooseMove(grid, whiteTurn, ep, providedLegalMoves)
	if type(grid) ~= "table" then return nil end
	local moves = (type(providedLegalMoves) == "table" and #providedLegalMoves > 0)
		and providedLegalMoves
		or generateLegalMoves(grid, whiteTurn, ep)
	if #moves == 0 then return nil end

	local bestMove = moves[1]
	local deadline = os.clock() + 0.55

	for d = 1, 4 do
		if os.clock() >= deadline and d > 1 then break end
		local curMove = bestMove
		local curScore = whiteTurn and -math.huge or math.huge
		local completed = true

		for _, m in ipairs(moves) do
			local ng, nextEp = applyMove(grid, m, whiteTurn)
			local sc = minimax(ng, d - 1, -math.huge, math.huge, not whiteTurn, nextEp, deadline)
			if whiteTurn then
				if sc > curScore then
					curScore, curMove = sc, m
				end
			else
				if sc < curScore then
					curScore, curMove = sc, m
				end
			end
			if os.clock() >= deadline and d > 1 then
				completed = false
				break
			end
		end

		if completed or d == 1 then
			bestMove = curMove
		end
	end

	return bestMove
end

return Engine
