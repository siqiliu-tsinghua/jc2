module

public import J2.Seven360.Double.Growth
public import J2.Seven360.Double.Places
public import J2.Light.Variance

/-! # Polynomial translation of the joint numerator table -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open RationalMinors

def shifted (q : K[X]) (L : ℕ → K[X]) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), slice (moveY q^j) i * L i

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_eq (q : K[X]) (L : ℕ → K[X]) (j : ℕ) :
    shifted q L j = L j + ∑ i ∈ Finset.range j, slice (moveY q^j) i * L i := by
  rw [shifted,Finset.sum_range_succ,slice_moveY_pow,one_mul,add_comm]

omit [CharZero K] [IsAlgClosed K] in
theorem shifted_rows (p : Rows P Q 40 6 A L') (q : K[X]) :
    Rows (translateY q P) (translateY q Q) 40 6 A (shifted q L') := by
  choose! R hR he using p
  have hs {n i : ℕ} {f : ℕ → Plane K} :
      slice (∑ t ∈ Finset.range n, f t) i = ∑ t ∈ Finset.range n, slice (f t) i := by
    simp [slice,stripe]
  intro j hj
  let g (i : ℕ) := slice (moveY q^j) i
  have hg : moveY q^j = ∑ i ∈ Finset.range (j+1), along (g i)*y K^i := by
    apply slice_ext
    intro l
    rw [hs]
    by_cases h₁ : l < j+1
    · rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr h₁),slice_along_term,ite_eq_left rfl]
      intro b _ hb
      rw [slice_along_term,ite_eq_right hb]
    rw [((bound_moveY q).pow j).slice_zero (by omega)]
    symm
    exact Finset.sum_eq_zero fun i hi => by rw [slice_along_term,ite_eq_right
      (by have := Finset.mem_range.mp hi; omega)]
  let S := ∑ i ∈ Finset.range (j+1), along (g i)*R i
  have h₁ : Fraction P (moveY q^j*Q) 40 A S := by
    choose! T hT using fun i hi => ((hR i hi).times (g i)).data
    refine ⟨bound_sum fun i hi => ((hR i (by have := Finset.mem_range.mp hi;omega)).times _).low,
      ∑ i ∈ Finset.range (j+1), T i,?_⟩
    unfold S
    rw [hg,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [mul_assoc, hT i (by have := Finset.mem_range.mp hi; omega)]
  have h₂ := h₁.move (-q)
  have hy : subst (x K) (moveY (-q)) (moveY q) = y K := by
    rw [moveY,moveY,map_sub,subst_y,subst_along,map_neg];ring
  rw [map_mul,map_pow,hy,show moveY (-q) = y K+along q by simp [moveY]] at h₂
  refine ⟨_,h₂,?_⟩
  have ht : Bound (axis 1) S (↑(39:ℕ)) := h₁.low.mono (by omega)
  change slice (translateY q S) 39 = _
  rw [ht.translateY_top]
  unfold S
  rw [hs,shifted]
  exact Finset.sum_congr rfl fun i hi => by
    rw [slice_along_mul,he i (by have := Finset.mem_range.mp hi; omega)]

omit [IsAlgClosed K] in
theorem depress (hp : Bound (axis 1) P 40) (ht : (slice P 40).natDegree = 48) :
    ∃ q : K[X], (slice (translateY q P) 39).natDegree ≤ 47 := by
  let A := C (40:K)*slice P 40
  have ha : A.natDegree = 48 := by rw [show A = _ from rfl,natDegree_C_mul (by norm_num),ht]
  let q := slice P 39/A
  let r := slice P 39%A
  have hq : r + A*q = slice P 39 := EuclideanDomain.mod_add_div _ _
  have hr : r.natDegree < A.natDegree := natDegree_mod_lt _ (by omega)
  refine ⟨-q,?_⟩
  have he : slice (translateY (-q) P) 39 = r := by
    rw [Light.shift_lead (m := 39) hp]
    norm_num [A,map_ofNat] at hq ⊢
    linear_combination -hq
  rw [he]; omega

omit [CharZero K] in
theorem move_sites (h : Sites 20 P Q f J {z,w} M) (q : K[X]) :
    ∃ F N, Sites 20 (translateY q P) (translateY q Q) F J {z-q.eval 0,w-q.eval 0} N := by
  let u := q.eval 0
  have ht : Face 2 3 4 3 20 (translateY q P) (translateY q Q) (f.comp (X+C u)) J := by
    have h₀ := h.translate u
    refine ⟨h₀.left,h₀.right,h₀.coprime,h₀.dp,h₀.bound,h₀.monic,h₀.degree,h₀.clock,
      ?_,?_,h.jn,?_⟩
    · rw [translateY,border_subst,map_add,border_y,border_along,h.first,pow_comp]
    · rw [translateY,border_subst,map_add,border_y,border_along,h.second,pow_comp]
    rw [translateY,localJac_subst_y,h.equation];simp [along_dy,y]
  have he (t : K) : (f.comp (X+C u)).rootMultiplicity t = f.rootMultiplicity (t+u) := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hm (t : K) : t+u ∈ ({z,w} : Finset K) ↔ t ∈ ({z-q.eval 0,w-q.eval 0} : Finset K) := by
    simp [u,eq_sub_iff_add_eq]
  exact ⟨_,sites ht h.size (fun t hl => (he t).trans (h.order _ ((hm t).mpr hl)))
    (fun t hl => (he t).trans_le (h.light _ (mt (hm t).mp hl)))⟩

end Double

end J2.Seven360
