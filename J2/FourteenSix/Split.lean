module

public import J2.FourteenSix.Child

/-! # From the fourteenfold point to the coefficient of the first centered moment -/

@[expose] public section
noncomputable section
namespace J2.FourteenSix
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G : Plane K} {f g l A B W : K[X]} {u v z J : K} {i j k N m n : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem choices : live 2 5 6 2 14 0 1 14 = [⟨1,6,22,11,8,[1]⟩] := by
  decide +kernel

omit [CharZero K] [IsAlgClosed K] in
private theorem on_grid {p : ℕ} (h : Bound (inward 1 6) P (-((↑(1:ℕ):ℤ)*p))) (a : K) :
    Grid (MvPolynomial.C a*focus 1 6 p P) 1 6 (-p) := by
  have he := (grid_C a 1 6).mul ((grid_one P).zero_child (a := 1) (b := 6) h)
  simpa [centerFace,focus] using he

omit [CharZero K] [IsAlgClosed K] in
private theorem pass (t : Tie P Q 2 5 14 1 6)
    (hv : Value (P^2) (y K^j*Q) 56 256 i v) (hj : j ≤ 2)
    (he : k+(j+70) = 6*i+55) {a : K} (ha : a ≠ 0) (b : K) :
    AtIndex ((MvPolynomial.C a*focus 1 6 28 P)^2)
      (y K^j*(MvPolynomial.C b*focus 1 6 70 Q)) 56 256 k (b/a^2*v) := by
  have hq : zoom 1 6 Q = x K^70*focus 1 6 70 Q :=
    zoom_eq (a := 1) (b := 6) (m := 70) (by simpa using t.second)
  have hq' : zoom 1 6 (y K^j*Q) = x K^(j+70)*(y K^j*focus 1 6 70 Q) := by
    rw [map_mul,map_pow,hq,show zoom 1 6 (y K) = x K^1*y K from subst_y _ _,
      pow_one,mul_pow,pow_add]
    ring
  have h := hv.zoom_to (by decide) t.ap t.bp (t.first.inward_power 2) hq' he
    (M := 256) (by omega)
  have hp : focus 1 6 56 (P^2) = (focus 1 6 28 P)^2 := by
    rw [focus,focus,← t.first.reindex_pow];rfl
  rw [hp] at h
  rw [mul_pow,← map_pow,mul_left_comm]
  exact h.scale (pow_ne_zero 2 ha) b

theorem leading (h : Chart P Q 2 5 6 2 14)
    (hv : Value (P^2) (y K^j*Q) 56 256 i v)
    (hi : i ≤ 7) (hj : j ≤ 2) (hl : i = 7 → 0 < j) :
    v = 0 ↔ ¬(i = 7 ∧ j = 1) := by
  obtain ⟨H,L,t,c,s,_,ho,hL⟩ := unique_split h h.parent_index (by decide +kernel)
    choices (by decide)
  by_cases he : 6*i+55 < j+70
  · have hh := ((bound_y K (inward 1 6)).pow j).mul t.second
    have hz := hv.early (by decide) t.ap t.bp (t.first.inward_power 2) (n := j+70)
      (hh.mono (by rw [inward_one];omega)) (by omega) (by omega)
    exact iff_of_true hz (by omega)
  obtain ⟨a,b,J,ha,hb,hf⟩ := normalized_child h t c s
  have hs (z : K) (hz : z ≠ 0) : (unitLeading (col H)).rootMultiplicity z ≤ 1 := by
    rw [ho.order hz]
    by_contra! hx
    have hh := (Opposite.masses_mem L).mpr ⟨z^6,(root_mem ho.ne).mpr (by omega),rfl⟩
    rw [hL,List.mem_singleton] at hh
    omega
  have ht := angle hf ho.order_zero (on_grid t.first a) (on_grid t.second b)
  let k := 6*i+55-(j+70)
  have hk : k ≤ 27 := by unfold k;omega
  have hw := selected hf ho.order_zero hs hk (pass t hv hj (by unfold k;omega) ha b)
  by_cases h₁ : i = 7 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := h₁
    rw [iff_false_intro (by exact not_not.mpr (And.intro rfl rfl) : ¬¬(7 = 7 ∧ 1 = 1)),iff_false]
    intro hz
    rw [hz,mul_zero,pow_one] at hw
    exact signal hf ho.order_zero ht hw
  have hh := ((bound_y K (inward 13 5)).pow j).mul ht.second
  have hz := hw.early (by decide) ht.ap ht.bp (ht.first.inward_power 2) (n := j+40)
    (hh.mono (by rw [inward_one];omega)) (by unfold k;omega) (by omega)
  exact iff_of_true ((mul_eq_zero.mp hz).resolve_left (div_ne_zero hb (pow_ne_zero _ ha))) h₁

end J2.FourteenSix
