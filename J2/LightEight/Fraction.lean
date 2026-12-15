module

public import J2.DoubleSeven.Below
public import J2.Poles.OuterClock

/-! # An integral second correction at the eightfold exterior group -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}

/-- At the first corrected centre, a proper fractional split below one
would require a pole order incompatible with its denominator. -/
private theorem no_fraction (a b n : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 8)
    (hn : 0 < n) (hn' : n < 8) (hd : b*n ≤ 8 ∨ b ∣ 8-n)
    (he : (16*(b:ℤ)-8*a) ∣ (4*(b:ℤ)+a)*n) : False := by
  have : ∀ a b n : Fin 9, 0 < a.val → a.val < b.val → 0 < n.val → n.val < 8 →
      b.val*n.val ≤ 8 ∨ b.val ∣ 8-n.val →
      ¬ (16*(b.val:ℤ)-8*a.val) ∣ (4*(b.val:ℤ)+a.val)*n.val := by decide +kernel
  exact this ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨n,by omega⟩ ha hab hn hn' hd he

omit [CharZero K] [IsAlgClosed K] in
theorem start_at (h : (border P).rootMultiplicity z = n) (hn : 0 < n) :
    Starts (center z P) n := by
  have hp : border P ≠ 0 := by intro he; simp [he] at h; omega
  constructor
  · rw [border_center]; exact comp_X_add_C_ne_zero_iff.mpr hp
  rw [border_center,← row_order_zero,order_comp hp (by rw [derivative_add,derivative_C]; simp)]
  simpa

theorem pole (hj : localJac 16 48 P Q = MvPolynomial.C J*x K^68) (hn : J ≠ 0)
    (hp : Bound (inward i j) P (-((i:ℤ)*8)))
    (hi : 0 < i) (hij : i ≤ j)
    (hF : f = border (reindex (inward i j) (-((i:ℤ)*8)) 1 P))
    (hd : f.natDegree = 8)
    (h : ∀ z, f.rootMultiplicity z ≠ 8) :
    ∃ z, 0 < f.rootMultiplicity z ∧
      (16*(j:ℤ)-8*i) ∣ (4*(j:ℤ)+i)*f.rootMultiplicity z := by
  subst f
  have hj' := inward_source hp (nonpos Q i j) hj
  rw [Int.cast_natCast,Nat.cast_ofNat,show (j:ℤ)*16+ -((i:ℤ)*8) = ((16*j-8*i:ℕ):ℤ) by omega,
    show (j:ℤ)*48+0 = ((48*j:ℕ):ℤ) by omega,
    show (-((i:ℤ)*8)+0+i+j*68).toNat = 68*j-7*i by omega] at hj'
  have h₀ : (j:K)*J ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hn
  obtain ⟨_,w,hw,he⟩ := outer_alternative (by omega) hj' h₀ (by omega)
    (by rw [hd]; omega) (by rw [hd]; exact h)
  rw [show ((68*j-7*i:ℕ):ℤ)-(16*j-8*i:ℕ)-(48*j:ℕ) = 4*(j:ℤ)+i by omega,
    show ((16*j-8*i:ℕ):ℤ) = 16*(j:ℤ)-8*i by omega] at he
  exact ⟨w,hw,he⟩

theorem integral (hs : Starts P 8)
    (hj : localJac 16 48 P Q = MvPolynomial.C J*x K^68) (hn : J ≠ 0) :
    Bound (inward 1 1) P (-8) := by
  obtain ⟨a,b,ha,hb,_,hp,hw⟩ := Residue.slope hs (by decide) (by decide : 0 < 16)
  by_cases hab : b ≤ a
  · simpa using Residue.weaken hp hb (u := 1) (v := 1) (by simpa)
  obtain ⟨hc,hw⟩ := hw (by omega)
  let f := border (reindex (inward a b) (-((a:ℤ)*8)) 1 P)
  have he : f = col (front P 8 a b) := hp.border_reindex 1
  have hd : f.natDegree = 8 := hs.column_degree ha hb hp
  have hg : Gaps b f := he.symm ▸ front_spacing ha hc
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have ht : f.rootMultiplicity 0 < 8 := by
    refine lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) ?_
    intro h
    obtain ⟨c,hc,hf'⟩ := full_multiplicity hf hd h
    rw [map_zero,sub_zero,he] at hf'
    exact hw.not_mono (col_pure_mono (homogeneous_face _ _ _) hb hc hf')
  have hv (z : K) : f.rootMultiplicity z ≠ 8 := by
    by_cases hz : z = 0
    · subst z; omega
    intro hx
    have hy := hg.order_bound hz
    rw [hx,hd] at hy
    omega
  obtain ⟨w,_,hw',hw''⟩ := hg.order_at_zero hf (by omega)
  have hb' := Nat.le_of_dvd (show 0 < b*f.rootMultiplicity w by positivity)
    (dvd_mul_right b (f.rootMultiplicity w))
  obtain ⟨z,hz,hz'⟩ := pole hj hn hp ha (by omega) rfl hd hv
  have ht' := (order_le_degree f z).trans_eq hd
  specialize hv z
  exfalso
  apply no_fraction a b (f.rootMultiplicity z) ha (by omega) (by omega) hz (by omega) _ hz'
  by_cases h₀ : z = 0
  · subst z
    right
    have ht'' : f.coeff (f.rootMultiplicity 0) ≠ 0 := by
      rw [row_order_zero]; exact coeff_natTrailingDegree_ne_zero.mpr hf
    rw [he] at ht''
    obtain ⟨u,hu,hu'⟩ := profile_hit (i := 1) ht''
    rw [he,← hu']
    exact inward_congruence hc hu
  · exact .inl ((hg.order_bound h₀).trans_eq hd)

end J2.LightEight
