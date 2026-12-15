module

public import J2.TwoTwentyEight.Specialize

/-! # The four homogeneous systems over the seventeenth-root algebra -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight.Candidate
open Polynomial Check

open Check.Packed

def lines (i j : Fin 5) : Mode → List Expr
  | .full => [merge (gapL false i j) (gapR false i j)]
  | .line => [gapL false i j,gapR false i j]
  | .short => [gapL false i j,gapR false i j,plain lastKey]
  | .pair => [plain lastKey,pairExpr i j]

def equations (i j : Fin 5) (m : Mode) :=
  equation i j :: (lines i j m ++ (Check.residual (quadrics m)).map (specialize i j))

def highCheck (i j : Fin 5) (l : Multipliers) :=
  force 5189 (equations i j .full) ((sixthKey*sixthKey)*(sixthKey*sixthKey)) l

def slopeExpr := merge (plain lastKey) (scale 1 (residue 5189 (2-554)) (plain sixthKey))

def extra (i j : Fin 5) (m : Mode) (e : Expr) :=
  equation i j :: e :: (lines i j m ++ (Check.residual (quadrics m)).map (specialize i j))

def slopeCheck (i j : Fin 5) (l : Multipliers) :=
  force 5189 (extra i j .line slopeExpr) (sixthKey*sixthKey) l

def reduced (i j : Fin 5) (m : Mode) := extra i j m (plain sixthKey)

abbrev Certificate := Multipliers × Multipliers × Multipliers

def verify (i j : Fin 5) (m : Mode) (l : Certificate) :=
  let ps := reduced i j m
  force 5189 ps (freeKey*freeKey) l.1 &&
    force 5189 ps (topKey*topKey) l.2.1 &&
    force 5189 ps (lastKey*lastKey) l.2.2

variable {K : Type*} [Field K] [CharP K 5189] (c : Candidate K) {m : Mode}

omit [CharP K 5189] in
theorem Read.sum {s t : Expr} {a b : K}
    (h : c.Read s a) (g : c.Read t b) (he : a+b = 0) : c.Read (merge s t) 0 :=
  he ▸ Means.merge h g

omit [CharP K 5189] in
theorem Read.vanish {s : Expr} {a : K} (h : c.Read s a) (he : a = 0) : c.Read s 0 :=
  he ▸ h

omit [CharP K 5189] in
theorem Read.prepend {s : Expr} {ps : List Expr} (h : c.Read s 0)
    (g : Relations c.assign angleKey ps) : Relations c.assign angleKey (s::ps) :=
  g.cons h

attribute [local irreducible] Means

theorem lines_ok (h : c.linear m) : Relations c.assign angleKey (lines c.i c.j m) := by
  have hd := c.plain_ok lastKey
  rw [c.last_val] at hd
  have hn : Relations c.assign angleKey [] := by simp [Relations]
  cases m with
  | full =>
    exact Read.prepend c (Read.sum c c.left_ok c.right_ok h) hn
  | line =>
    obtain ⟨hl,hr⟩ := h
    exact Read.prepend c (Read.vanish c c.left_ok hl)
      (Read.prepend c (Read.vanish c c.right_ok hr) hn)
  | short =>
    obtain ⟨hl,hr,h₅⟩ := h
    rw [h₅] at hd
    exact Read.prepend c (Read.vanish c c.left_ok hl)
      (Read.prepend c (Read.vanish c c.right_ok hr) (Read.prepend c hd hn))
  | pair =>
    obtain ⟨h₅,hp⟩ := h
    rw [h₅] at hd
    exact Read.prepend c hd (Read.prepend c (Read.vanish c c.pair_ok hp) hn)

theorem equations_ok (h : c.linear m) (hq : Zeroes c.assign (Check.residual (quadrics m))) :
    Relations c.assign angleKey (equations c.i c.j m) := by
  apply Relations.cons _ c.angle_ok
  apply (c.lines_ok h).append
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have he := c.specialize_ok s
  rwa [hq s hs] at he

theorem slope_ok : c.Read slopeExpr c.slopeLine := by
  have h := (c.plain_ok lastKey).merge ((c.plain_ok sixthKey).scalar (c.enc_res (2-554)))
  have hm : (model K).coeff 1 = 554 := by simp [model,coeff_ofNat_mul]
  rw [slopeLine,hm]
  rw [c.last_val,c.sixth_val,Int.cast_sub,Int.cast_ofNat,Int.cast_ofNat] at h
  exact h

omit [CharP K 5189] in
theorem insert {e : Expr} (hs : Relations c.assign angleKey (equations c.i c.j m))
    (he : c.Read e 0) : Relations c.assign angleKey (extra c.i c.j m e) := by
  intro r h
  rcases List.mem_cons.mp h with h|h
  · exact hs _ (List.mem_cons.mpr (.inl h))
  rcases List.mem_cons.mp h with rfl|h
  · exact he
  exact hs _ (List.mem_cons.mpr (.inr h))

include c in
theorem impossible_of_certs {w : Fin 5 → Fin 5 → Multipliers}
    (high : ∀ i j, highCheck i j (w i j) = true)
    {v : Fin 5 → Fin 5 → Multipliers} (slope : ∀ i j, slopeCheck i j (v i j) = true)
    (certs : ∀ i j m, ∃ l, verify i j m l = true) : False := by
  obtain ⟨⟨m,hm,h₆,hq⟩,hn⟩ := c.project
  obtain ⟨l,hl⟩ := certs c.i c.j m
  simp only [verify,Bool.and_eq_true] at hl
  have hs := c.equations_ok hm hq
  have he : value c.assign sixthKey = 0 := by
    rcases h₆ with rfl|⟨rfl,hs'⟩|hd
    · have ht := hs.square (x := sixthKey*sixthKey) (p := 5189) (l := w c.i c.j) (high c.i c.j)
      rw [value_mul] at ht
      exact mul_self_eq_zero.mp ht
    · have hg := c.insert hs (Read.vanish c c.slope_ok hs')
      exact hg.square (slope c.i c.j)
    rw [c.sixth_val,hd]
  have hr : Relations c.assign angleKey (reduced c.i c.j m) := by
    exact c.insert hs (Read.vanish c (c.plain_ok sixthKey) he)
  apply hn
  rw [← c.free_val,← c.top_val,← c.last_val,← c.sixth_val]
  exact ⟨hr.square hl.1.1,hr.square hl.1.2,hr.square hl.2,he⟩

end J2.TwoTwentyEight.Candidate
