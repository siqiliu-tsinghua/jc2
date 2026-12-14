module

public import J2.Transfer.Last
public import J2.Path.Routes
public import J2.Cover.Orbit

/-! # Period and mass of the nonzero orbits on an inherited face -/

@[expose] public section
noncomputable section
namespace J2

open Polynomial
variable {K : Type*} [Field K] {P : Plane K} {a b m s d E : ℕ} {g : Polynomial K}

theorem denominator_mul (n c : ℕ) : n ∣ c*denominator n c := by
  refine ⟨c/n.gcd c,?_⟩
  rw [denominator,← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _),mul_comm c,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]

theorem Grid.period (h : Grid P 0 d 0) (ha : a.Coprime b) (hb : 0 < b) (hd : 0 < d)
    {i j : ℕ} (hi : (col (front P m a b)).coeff i ≠ 0)
    (hj : (col (front P m a b)).coeff j ≠ 0) (hl : i < j) :
    denominator (d*b) a ∣ j-i := by
  obtain ⟨q,_,he,hq⟩ := h.gap ha hb hi hj hl
  rw [he]
  apply denominator_dvd (Nat.mul_pos hd hb)
  rw [mul_comm d,mul_left_comm a]
  simp only [mul_zero,add_zero] at hq
  exact Nat.mul_dvd_mul_left b hq

theorem periodic_span [CharZero K] [IsAlgClosed K] (hs : 0 < s) (hg : g ≠ 0)
    (hp : ∀ ⦃i j : ℕ⦄, g.coeff i ≠ 0 → g.coeff j ≠ 0 → i < j → s ∣ j-i)
    (hd : ∀ z : K, z ≠ 0 → E ∣ g.rootMultiplicity z) :
    s*E ∣ g.natDegree-g.rootMultiplicity 0 := by
  obtain ⟨f,hf,h₀⟩ := order_factor hg 0
  rw [map_zero,sub_zero] at hf
  let e := g.rootMultiplicity 0
  have he : g.coeff e ≠ 0 := by
    unfold e; rw [row_order_zero]
    exact coeff_natTrailingDegree_ne_zero.mpr hg
  have ht := expand_contract_of_support (f := f) hs (by
    intro i hi
    by_cases h : i = 0
    · simp [h]
    have hl : g.coeff (i+e) ≠ 0 := by
      conv_lhs => arg 1; rw [hf]
      rw [coeff_X_pow_mul]; exact hi
    simpa using hp he hl (by omega))
  have ho : Orbits g (contract s f) s e := by
    refine ⟨hs,?_,by rw [← ht]; exact hf⟩
    have hh := congrArg (eval 0) ht
    rw [expand_eval,zero_pow hs.ne'] at hh
    exact hh ▸ h₀
  have hdz := mass_dvd (k := E) ho.ne (fun z hz => by
    obtain ⟨t,hn,he⟩ := ho.realize z hz
    rw [← he]; exact hd _ hn)
  rw [rootMultiplicity_eq_zero ho.nz,Nat.sub_zero] at hdz
  change s*E ∣ g.natDegree-e
  rw [ho.total,Nat.add_sub_cancel_left]
  exact Nat.mul_dvd_mul_left _ hdz

theorem Grid.tight [CharZero K] [IsAlgClosed K] (h : Grid P 0 d 0)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < E)
    (hc : a.Coprime b) (hf : col (front P m a b) = g)
    (hm : g.natDegree = m) (hn : g.rootMultiplicity 0 < m)
    (ht : a*m < b*(2*d*E)) (hx : ∀ z : K, z ≠ 0 → E ∣ g.rootMultiplicity z) :
    ∃ s : ℕ, 0 < s ∧ a*s = d*b ∧ s*E ∣ m-g.rootMultiplicity 0 ∧ Gaps s g := by
  have hg : g ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hm; omega
  let s := denominator (d*b) a
  have hs := denominator_pos (c := a) (Nat.mul_pos hd hb)
  have hp : ∀ ⦃i j : ℕ⦄, g.coeff i ≠ 0 → g.coeff j ≠ 0 → i < j → s ∣ j-i := by
    rw [← hf]
    intro i j; exact h.period hc hb hd
  have hi := periodic_span hs hg hp hx
  rw [hm] at hi
  refine ⟨s,hs,?_,hi,?_⟩
  case refine_2 =>
    intro i j hi hj hl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (hp hi hj hl)
    omega
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) hi
  have h₂ : a*s < d*b*2 := by
    apply lt_of_mul_lt_mul_right _ he.le
    rw [mul_assoc a]
    exact (Nat.mul_le_mul_left a (h₁.trans (Nat.sub_le _ _))).trans_lt
      (ht.trans_eq (by ring))
  obtain ⟨i,hi'⟩ := denominator_mul (d*b) a
  change a*s = d*b*i at hi'
  have hi'' : i < 2 := lt_of_mul_lt_mul_left (by rwa [hi'] at h₂) (Nat.zero_le (d*b))
  have h₃ : 0 < a*s := Nat.mul_pos ha hs
  interval_cases i <;> simp_all only [mul_zero,mul_one]
  omega

end J2
