module

public import J2.Local.Child

/-! # When a tie comes from a translated pure power -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {r s k a b : ℕ} {z : K}

section
open Polynomial

theorem full_multiplicity {f : Polynomial K} (hf : f ≠ 0) (hd : f.natDegree = k)
    (hz : f.rootMultiplicity z = k) :
    ∃ α : K, α ≠ 0 ∧ f = Polynomial.C α * (Polynomial.X - Polynomial.C z)^k := by
  obtain ⟨g,hg,hne⟩ := order_factor hf z
  rw [hz] at hg
  have hn : g ≠ 0 := fun hh => hne (by rw [hh,Polynomial.eval_zero])
  have he := congrArg natDegree hg
  rw [hd,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hn,natDegree_pow,
    natDegree_X_sub_C,mul_one] at he
  have hc := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  refine ⟨g.coeff 0,fun hz => hn (by rw [hc,hz,map_zero]),?_⟩
  rw [← hc,hg,mul_comm]

theorem coeff_second_power [CharZero K] (hz : z ≠ 0) (hk : 0 < k)
    {α : K} (hα : α ≠ 0) :
    (Polynomial.C α * (Polynomial.X - Polynomial.C z)^k).coeff (k-1) ≠ 0 := by
  rw [sub_eq_add_neg,← map_neg,Polynomial.coeff_C_mul,coeff_X_add_C_pow,
    Nat.choose_symm (by omega : 1 ≤ k),Nat.choose_one_right]
  exact mul_ne_zero hα (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz))
    (Nat.cast_ne_zero.mpr hk.ne'))

end

theorem col_pure_mono (hh : IsWeightedHomogeneous (inward a b) H (-((a:ℤ)*k)))
    (hb : 0 < b) {α : K} (hα : α ≠ 0)
    (he : col H = Polynomial.C α * Polynomial.X^k) : MonoAt H 0 k := by
  have hh' : IsWeightedHomogeneous (inward a b) (C α * (y K)^k) (-((a:ℤ)*k)) := by
    have hy := ((isWeightedHomogeneous_X K (inward a b) 1).pow k).C_mul α
    rwa [nsmul_eq_mul,inward_one,mul_neg,mul_comm (k:ℤ)] at hy
  refine ⟨α,hα,?_⟩
  rw [pow_zero,one_mul]
  apply profile_injective hh hh' (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega)
  change col _ = col _
  rw [he,map_mul,map_pow,col_C,col_y]

theorem Split.nonzero_center (h : Split P Q H r s k a b) (hb : 0 < b)
    (hz : (col H).rootMultiplicity z = k) : z ≠ 0 := by
  obtain ⟨α,hα,he⟩ := full_multiplicity (h.col_ne hb) (h.degree hb) hz
  intro hz'
  rw [hz',map_zero,sub_zero] at he
  exact h.wide.not_mono (col_pure_mono h.hom hb hα he)

theorem Split.integer [CharZero K] (h : Split P Q H r s k a b)
    (hb : 0 < b) (hc : Nat.Coprime a b) (hk : 0 < k)
    (hz : (col H).rootMultiplicity z = k) : b = 1 := by
  obtain ⟨α,hα,he⟩ := full_multiplicity (h.col_ne hb) (h.degree hb) hz
  have hn := coeff_second_power (h.nonzero_center hb hz) hk hα
  rw [← he] at hn
  obtain ⟨m,hm,h₀⟩ := profile_hit hn
  have hh := h.shape hm
  have hmul : a*(m 1)+a = a*k := by rw [← Nat.mul_succ,h₀,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have hd : b ∣ a := ⟨m 0,by omega⟩
  exact Nat.eq_one_of_dvd_one (hc.symm.dvd_of_dvd_mul_left (by simpa using hd))

def shiftY (a : ℕ) (z : K) : Plane K := y K + C z*x K^a

theorem shiftY_hom (a : ℕ) (z : K) :
    IsWeightedHomogeneous (inward a 1) (shiftY a z) (inward a 1 1) := by
  have hx := ((isWeightedHomogeneous_X K (inward a 1) 0).pow a).C_mul z
  rw [nsmul_eq_mul,inward_zero,mul_neg,mul_one] at hx
  exact (isWeightedHomogeneous_X K (inward a 1) 1).add hx

theorem Split.translate (h : Split P Q H r s k a 1)
    (hz : (col H).rootMultiplicity z = k) : MonoAt (subst (x K) (shiftY a z) H) 0 k := by
  have hh := homogeneous_subst h.hom (isWeightedHomogeneous_X K (inward a 1) 0)
    (shiftY_hom a z)
  obtain ⟨α,hα,he⟩ := full_multiplicity (h.col_ne (by decide)) (h.degree (by decide)) hz
  apply col_pure_mono hh (by decide) hα
  rw [col_subst,he,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,
    Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp]
  simp [shiftY]

theorem shiftY_front (h : Bound (inward a 1) P (-((a:ℤ)*k))) (z : K) :
    Bound (inward a 1) (subst (x K) (shiftY a z) P) (-((a:ℤ)*k)) ∧
    front (subst (x K) (shiftY a z) P) k a 1 = subst (x K) (shiftY a z) (front P k a 1) := by
  have hu := isWeightedHomogeneous_X K (inward a 1) 0
  have hv := shiftY_hom a z
  have hu' := bound_of_homogeneous hu
  have hv' := bound_of_homogeneous hv
  refine ⟨h.subst hu' hv',?_⟩
  unfold front
  rw [Nat.cast_one,h.face_subst hu' hv',hu.weightedHomogeneousComponent_same,
    hv.weightedHomogeneousComponent_same]

end J2
