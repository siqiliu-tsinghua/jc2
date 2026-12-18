module

public import J2.Twenty345.Seven.Align

/-! # Normalize both affine polynomials at the same seven-adic place -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B U E : Polynomial A} {r : A}

theorem framed [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P Q : K[X]} {u₀ c₀ v₀ : K} (h : Link f S M u₀ c₀ P Q v₀) (A : ValuationSubring K) :
    ∃ (x : K → A) (u : A) (B U : Polynomial A), Patch S x M u ∧ Law S x M B ∧
      Align S x M B U ∧ B.natDegree = 1 ∧ U.natDegree = Q.natDegree ∧
      ∃ a d r : K, d ≠ 0 ∧ (∀ j ∈ S, j = a+d*A.subtype (x j)) ∧
        B.map A.subtype = C r*P.comp (C a+C d*X) := by
  obtain ⟨x,u,B,hx,hl,hd',a,d,r,hd,hr,he,hB⟩ := h.adapted A
  let T := Q.comp (C a+C d*X)
  have ht (j : K) (hj : j ∈ S) : T.eval (A.subtype (x j)) = Q.eval j := by
    simp only [T,eval_comp,eval_add,eval_mul,eval_X,eval_C,← he j hj]
  have hn : T ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num S M 3 by rw [h.shape.triples];decide)
    apply (h.at_triple hi).1
    rw [← ht i (mem_fibre.mp hi).1,hz,eval_zero]
  obtain ⟨k,_,hk,⟨U,hU,rfl⟩,hu⟩ := Good.RedPoly.primitive A hn
  refine ⟨x,u,B,U,hx,hl,⟨hu,1,constant_one _,?_⟩,hd'.trans h.linearA,?_,a,d,r,hd,he,hB⟩
  · have hv (j : K) (hj : j ∈ fibre S M 3) :
        A.subtype (B.eval (x j)^5*U.eval (x j)) =
          r^5*k*v₀*d^num S M 0 * A.subtype ((part S x M 0).eval (x j)) := by
      have hj' := (mem_fibre.mp hj).1
      have hf := scale_part (m := M) (w := id) (q := A.subtype ∘ x) (e := a) (f := d) he hj'
      rw [map_mul,map_pow,← eval_map_apply,hB,eval_mul,eval_C,eval_comp,
        eval_add,eval_mul,eval_C,eval_C,eval_X,← he j hj',← eval_map_apply,hU,eval_mul,eval_C,
        ht j hj',mul_pow,← eval_map_apply,part_map]
      rw [id_eq] at hf
      rw [Function.comp_apply] at hf
      linear_combination r^5*k*(h.eqn j hj) + r^5*k*v₀*hf
    intro i hi j hj
    simp only [eval_one,mul_one]
    apply A.subtype_injective
    rw [map_mul,hv j hj,map_mul (A.subtype) ((part S x M 0).eval (x j)),hv i hi]
    ring
  rw [← natDegree_map_eq_of_injective A.subtype_injective,hU,natDegree_C_mul hk]
  unfold T
  rw [natDegree_comp,natDegree_add_eq_right_of_natDegree_lt (by
    rw [natDegree_C_mul_X _ hd,natDegree_C]; decide),natDegree_C_mul_X _ hd,mul_one]

theorem normalized [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P Q : K[X]} {u₀ c₀ v₀ : K} (h : Link f S M u₀ c₀ P Q v₀) (A : ValuationSubring K) :
    ∃ (x : K → A) (u : A) (B U : Polynomial A), Patch S x M u ∧ Law S x M B ∧
      Align S x M B U ∧ B.natDegree = 1 ∧ U.natDegree = Q.natDegree := by
  obtain ⟨x,u,B,U,p,l,g,hb,hu,_⟩ := framed h A
  exact ⟨x,u,B,U,p,l,g,hb,hu⟩

end J2.Twenty345.Seven
