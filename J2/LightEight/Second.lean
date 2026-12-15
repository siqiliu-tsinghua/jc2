module

public import J2.LightEight.First

/-! # Two common inverse-power coefficients at the light group -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}

abbrev sheet (P : Plane K) := DoubleSeven.along P 32

/-- The three successive coefficients after the leading linear term. -/
structure Chain (P : Plane K) (w κ μ : K) : Prop where
  axial : Full (sheet P) w
  next : Full (turn w (sheet P)) κ
  last : (border (turn κ (turn w (sheet P)))).rootMultiplicity μ = 8

omit [CharZero K] [IsAlgClosed K] in
theorem turned (h : Outer P Q R f J) (hg : DiagonalGroup P 8 32 2 (X-C w))
    (t : Full (sheet P) w) (κ : K) :
    ∃ U j, localJac 16 48 (center κ (turn w (sheet P))) U =
      MvPolynomial.C j*x K^68 ∧ j ≠ 0 := by
  have hp := hg.top.bound
  have hq : Bound (dir 1 0) Q 60 := by
    intro d hd
    have hh := h.boundQ d hd
    rw [wt_dir] at hh ⊢
    omega
  have hw : dir 1 0 = inward 0 (-1) := by funext i; simp [inward]
  rw [hw] at hp hq
  have he := inward_source hp hq h.equation
  rw [← hw] at he
  norm_num at he
  have hx : localJac 24 48 (center w (sheet P)) (center w (DoubleSeven.along Q 60)) =
      MvPolynomial.C (-J)*x K^75 := by
    rw [center,localJac_subst_y]
    change subst _ _ (localJac _ _ (reindex _ 32 1 P) (reindex _ 60 1 Q)) * _ = _
    rw [he]
    simp [y]
  have ht := inward_source t.bound (nonpos (center w (DoubleSeven.along Q 60)) 1 1) hx
  norm_num at ht
  refine ⟨center κ (zoom 1 1 (center w (DoubleSeven.along Q 60))),-J,?_,neg_ne_zero.mpr h.jn⟩
  rw [center,localJac_subst_y,turn,zoom_zero,Nat.cast_one,ht]
  simp [y]

theorem chain (h : Outer P Q R f J) (hg : DiagonalGroup P 8 32 2 (X-C w)) :
    ∃ κ μ, Chain P w κ μ := by
  have t := single h hg
  obtain ⟨κ,hκ⟩ := first h hg t
  obtain ⟨U,j,he,hj⟩ := turned h hg t κ
  have hs := start_at hκ (by decide)
  have e := integral hs he hj
  have v : Full (turn w (sheet P)) κ := ⟨hκ,e⟩
  refine ⟨κ,?_⟩
  by_contra! hn
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (center κ (turn w (sheet P))) (-((↑(1:ℕ):ℤ)*8)) :=
    by simpa using e
  obtain ⟨z,hz,hz'⟩ := pole he hj hb (by decide) le_rfl rfl v.degree
    (fun z ht => hn z ⟨t,v,ht⟩)
  have hd := (order_le_degree _ z).trans_eq v.degree
  let n := (border (turn κ (turn w (sheet P)))).rootMultiplicity z
  change 0 < n at hz
  change n ≤ 8 at hd
  have he' : (8:ℤ) ∣ 5*n := by simpa [turn,n] using hz'
  have heq : n = 8 := by omega
  exact hn z ⟨t,v,heq⟩

end J2.LightEight
