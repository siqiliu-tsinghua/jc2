module

public import J2.GD.Positive.Face
public import J2.Primitive.Test
public import J2.Opposite.Masses

/-! # All orbit multiplicities enter both primitivity tests -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z a : K} {f L κ : Polynomial K}
  {g r s M B u v D c k i j n : ℕ} {l : List ℕ}

namespace GD

def common (n : ℕ) : List ℕ → ℕ
  | [] => n
  | i :: t => Nat.gcd i (common n t)

theorem dvd_common {A : ℕ} (hn : D ∣ n*A) (ht : ∀ i ∈ l, D ∣ i*A) :
    D ∣ common n l*A := by
  induction l with
  | nil => exact hn
  | cons i t ih =>
    rw [common,← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (ht i (by simp)) (ih (fun j hj => ht _ (by simp [hj])))

variable [CharZero K]

theorem rigid (hp : f ≠ 0) (hn : f.natDegree = n) (hd : 0 < n) (hr : 0 < r) (hD : 0 < D)
    (hm : ∀ i ∈ l, ∃ x : K, f.rootMultiplicity x = i)
    (hc : D.Coprime (common n l)) (ha : a ≠ 0) (z : K) :
    Primitive.Rigid r D (C a * (f.comp (X+C z))^r) := by
  intro A F hF h
  have hd₁ := mul_pos (Nat.cast_pos.mpr hr : 0 < (r:ℤ)) (Nat.cast_pos.mpr hD)
  have ht := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hp
  have ht' := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero r ht)
  have hd₂ : (C a * (f.comp (X+C z))^r).natDegree = r*n := by
    rw [natDegree_C_mul ha,natDegree_pow,natDegree_comp,hn,natDegree_X_add_C,mul_one]
  have hd₃ : 0 < (C a * (f.comp (X+C z))^r).natDegree := by rw [hd₂]; exact Nat.mul_pos hr hd
  have hdiv {j i : ℕ} (he : (r:ℤ)*D*j = A*(r*i:ℕ)) : D ∣ i*A.natAbs := by
    have hh : (i:ℤ)*A = D*(j:ℤ) := by
      rw [Nat.cast_mul] at he
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r:ℤ) ≠ 0)
      linear_combination -he
    have hv := Int.natAbs_dvd_natAbs.mpr (show (D:ℤ) ∣ (i:ℤ)*A from ⟨_,hh⟩)
    simpa [Int.natAbs_mul] using hv
  have h₀ := h.degrees hd₁ ht' hF hd₃
  rw [hd₂] at h₀
  apply Int.dvd_natAbs.mp
  apply Int.ofNat_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  apply dvd_common (hdiv h₀)
  intro i hi
  obtain ⟨x,hx⟩ := hm i hi
  have h₁ := h.orders hd₁ ht' hF hd₃ (x-z)
  rw [rootMultiplicity_mul ht',rootMultiplicity_C,zero_add,order_pow ht,
    order_comp hp (by simp),eval_add,eval_X,eval_C,sub_add_cancel,hx] at h₁
  exact hdiv h₁

variable [IsAlgClosed K]

theorem Positions.orders {p m : ℕ} (h : Positions c D p j m f L κ)
    (hf : f ≠ 0) (hi : i ∈ Opposite.masses L) :
    ∃ x : K, x ≠ 0 ∧ f.rootMultiplicity x = i := by
  obtain ⟨a,ha,rfl⟩ := (Opposite.masses_mem L).mp hi
  have hh : a ≠ 0 := by
    intro h₀; subst a
    exact h.orbits.nz ((mem_roots h.orbits.ne).mp (Multiset.mem_toFinset.mp ha))
  obtain ⟨x,hx,h₁⟩ := h.orbits.realize a hh
  exact ⟨x,hx,by rwa [unit_order hf] at h₁⟩

end GD

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Branch.reroot (h : Branch P Q H z g r s M B u v D c k)
    (ha : a ≠ 0) (he : (row H).rootMultiplicity a = i) (hi : D < c*i) :
    Branch P Q H a g r s M B u v D c i := by
  have hb := (mixed_gaps h.edge.primitive h.edge.up h.edge.pos h.homogeneous).order_bound ha
  rw [he,h.row_degree] at hb
  exact ⟨h.minimal,h.degrees,{h.edge with heavy := hi, multiple := hb},h.crossing,
    h.base_ne,h.homogeneous,h.leading_left,h.leading_right,h.powers,ha,he⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Branch.strict_clock (h : Branch P Q H z g r s M B u v D c k) :
    c < (r+s)*D := by
  have hh := Nat.le_mul_of_pos_left D (Nat.add_pos_left h.degrees.left_pos s)
  have := h.edge.sum
  have := h.edge.pos
  have := h.edge.slope
  have := h.edge.lower
  omega

theorem Branch.all_terminal (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u j ((row H).rootMultiplicity 0) (row H) L κ)
    (hc : D.Coprime (GD.common M (Opposite.masses L)) ∨
      D.Coprime (GD.common B (Opposite.masses L))) :
    Sieve.terminal r s D c k = true := by
  obtain ⟨_,hs⟩ := h.row_clock
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  rcases hc with hc|hc
  · apply h.chart.rigid_test h.strict_clock
    rw [centerFace,border_subst,h.leading_left.bound.border_reindex,profile_zero,
      he,map_mul,map_pow,row_C,map_add,border_y,border_C,mul_comp,C_comp,pow_comp]
    apply GD.rigid hs.nz h.row_degree (by have := h.edge.height; have := h.edge.above; omega)
      h.degrees.left_pos h.edge.dp _ hc hp
    intro i hi
    obtain ⟨a,_,ha⟩ := ho.orders hs.nz hi
    exact ⟨a,ha⟩
  obtain ⟨a,_,ha⟩ := h.col_lift
  apply (h.col_chart_at ha).rigid_test h.strict_clock
  rw [centerFace_border h.leading_left.bound he]
  apply GD.rigid h.col_ne h.col_degree (by have := h.edge.height; omega)
    h.degrees.left_pos h.edge.dp _ hc hp
  intro i hi
  obtain ⟨x,hx,h₁⟩ := ho.orders hs.nz hi
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq x h.edge.pos
  have hn : w ≠ 0 := fun hz => hx (by rw [← hw,hz,zero_pow h.edge.pos.ne'])
  have hv : (row H).comp (X^v) ≠ 0 := by
    rw [← expand_eq_comp_X_pow]
    exact (expand_ne_zero h.edge.pos).mpr hs.nz
  refine ⟨w^u,?_⟩
  rw [← order_comp_pow h.col_ne hn h.edge.up,mixed_projections h.homogeneous,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero D X_ne_zero) hv),
    rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero _ hn),
    zero_add,order_comp_pow hs.nz hn h.edge.pos,hw,h₁]

end J2
