module

public import J2.Mother26.Aligned
public import J2.GD.Positive.Positions
public import J2.GD.Orders

/-! # The degree-thirteen polynomial of squared roots

The odd clock descends to the squared variable. Dividing by the
distinct factors of the column leaves a cubic and a quadratic. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {g L M R T : Polynomial K}
    {a b j : K}

def radialEquation (M T : Polynomial K) :=
  6*((8*X+1)*M*T-X*(X-1)*derivative M*T-2*X*(X-1)*M*derivative T)

private theorem shrink (h : Clock 3 6 (expand K 2 L) (X*expand K 2 R) 1) :
    6*X*R*derivative L-6*L*(R+2*X*derivative R) = L := by
  apply expand_injective (by decide : 0 < 2)
  have he := h.eqn
  rw [derivative_mul,derivative_X,derivative_expand,derivative_expand] at he
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,map_one] at he
  simp only [map_sub,map_add,map_mul,expand_X,map_ofNat]
  linear_combination he

private theorem remove (hl : L = (X-C 1)^11*M) (hr : R = (X-C 1)*M*T)
    (hn : L ≠ 0) (hc : 6*X*R*derivative L-6*L*(R+2*X*derivative R) = L) :
    radialEquation M T = 1 := by
  apply mul_right_cancel₀ hn
  rw [hl,hr,derivative_mul,derivative_mul,derivative_mul,derivative_pow,
    derivative_X_sub_C] at hc
  rw [hl,radialEquation,map_one]
  norm_num [map_ofNat] at hc
  linear_combination hc

variable [CharZero K]

private theorem odd (h : Orbits g L 2 0) (hg : g.natDegree = 26)
    (hc : ∃ S, Clock 3 6 g S 1) :
    ∃ R, R.natDegree ≤ 6 ∧ Clock 3 6 (expand K 2 L) (X*expand K 2 R) 1 := by
  obtain ⟨S,hs⟩ := hc
  have hn : 0 < L.natDegree := by rw [h.total] at hg; omega
  obtain ⟨κ,hκ⟩ := orbit_part_exists (m := 3) (n := 6) (k := 6)
    h (by decide) hn (by decide) (by rw [hg])
  obtain ⟨c,_,ha⟩ := Part.scalar hκ (by decide) hs.source
  obtain ⟨d,he⟩ := Part.form hκ (h.centered (by decide) hn) hs ha
  refine ⟨C c+C d*κ,?_,?_⟩
  · exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans_eq
      (hκ.data h.pp).2))
  rw [map_add,map_mul,expand_C,expand_C,mul_add,mul_comm X (C c),mul_left_comm X (C d),← he]
  simpa only [h.split,pow_zero,one_mul] using hs

variable [IsAlgClosed K]

private theorem clear_roots (ho : Orbits g L 2 0) (hp : ∀ v : K, v^2 ≠ 1 → g.rootMultiplicity v ≤ 1)
    (hl : L = (X-C 1)^11*M) (hm : M.eval 1 ≠ 0)
    (hc : Clock 3 6 (expand K 2 L) (X*expand K 2 R) 1) : (X-C 1)*M ∣ R := by
  have hn : M ≠ 0 := by rintro rfl; simp at hm
  have hne := mul_ne_zero (X_sub_C_ne_zero (1:K)) hn
  apply dvd_of_orders hne
  intro w
  by_cases hz : w = 0
  · subst w
    rw [rootMultiplicity_eq_zero (by
      have hh := ho.nz
      rw [hl,eval_mul] at hh
      simp [IsRoot,right_ne_zero_of_mul hh])]
    exact Nat.zero_le _
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  have hv' : v ≠ 0 := fun e => hz (by rw [← hv,e]; simp)
  have ha : ((X-C 1)*M).rootMultiplicity w ≤ 1 := by
    rw [rootMultiplicity_mul hne]
    by_cases he : w = 1
    · rw [he]
      rw [rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero hm]
    have hr := hp v (hv ▸ he)
    rw [ho.order hv',hv,hl,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _
      (X_sub_C_ne_zero _)) hn),order_pow (X_sub_C_ne_zero _)] at hr
    omega
  by_cases hh : ((X-C 1)*M).IsRoot w
  · have hh' : L.IsRoot w := by simpa [hl,IsRoot] using hh
    have hr := (hc.at_root (z := v) (by rw [IsRoot,expand_eval,hv]; exact hh')).1
    rw [IsRoot,eval_mul,eval_X,expand_eval,hv] at hr
    have hR : R ≠ 0 := by intro h; exact hc.nonzero (by rw [h,map_zero,mul_zero])
    exact ha.trans ((rootMultiplicity_pos hR).mpr ((mul_eq_zero.mp hr).resolve_left hv'))
  rw [rootMultiplicity_eq_zero hh]
  exact Nat.zero_le _

theorem Aligned.radial (h : Aligned P Q g a b j) :
    ∃ M T : Polynomial K, g = (X^2-1)^11*expand K 2 M ∧ M.eval 1 ≠ 0 ∧
      M.natDegree = 2 ∧ T.natDegree ≤ 3 ∧ radialEquation M T = 1 := by
  obtain ⟨L,ho⟩ := h.orbit
  have hh := h.pair
  have hd := hh.degree
  rw [ho.total] at hd
  have hx := hh.roots 1 rfl
  rw [ho.order one_ne_zero,one_pow] at hx
  obtain ⟨M,hl,hm⟩ := order_factor ho.ne 1
  rw [hx] at hl
  have hn : M ≠ 0 := by rintro rfl; simp at hm
  have dm : M.natDegree = 2 := by
    rw [hl,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn,
      natDegree_pow,natDegree_X_sub_C] at hd
    omega
  obtain ⟨R,dr,hc⟩ := odd ho hh.degree hh.clock
  obtain ⟨T,ht⟩ := clear_roots ho (fun v he => hh.rest v (by rwa [one_pow])) hl hm hc
  have ht' : T ≠ 0 := by intro h; exact hc.nonzero (by rw [ht,h,mul_zero,map_zero,mul_zero])
  rw [ht,natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) hn) ht',
    natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,dm] at dr
  refine ⟨M,T,?_,hm,dm,by omega,remove hl ht ho.ne (shrink hc)⟩
  rw [ho.split,hl,map_mul,map_pow,map_sub,expand_X,map_one,map_one,pow_zero,one_mul]

end J2.Mother26
