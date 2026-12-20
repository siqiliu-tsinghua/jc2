module

public import J2.TriplePair392.Columns

/-! # The leading coefficient and the full finite expansion -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

theorem sum_flat {α β R : Type*} [AddCommMonoid R] (s : List α) (f : α → List β)
    (g : β → R) : ((s.flatMap f).map g).sum = (s.map fun i => ((f i).map g).sum).sum := by
  induction s <;> simp_all

def term (e : ℕ) (p : Row K) (s : Site) : Plane K :=
  x K^s.1 * vertical (Polynomial.C (p s.1 s.2) * W K (e*4+s.1) s.2)

def plane (e : ℕ) (p : Row K) (s : List Site) := (s.map (term e p)).sum

theorem top_column {p : Row K} (hs : Shape P e)
    (h : coeffX P (e*2) =
      ((indices (e*4+e*2) (low e (e*2))).map fun j =>
        Polynomial.C (p (e*2) j)*W K (e*4+e*2) j).sum) :
    p (e*2) 0 = 1 := by
  have hl : indices (e*4+e*2) (low e (e*2)) = [0] := by
    unfold indices
    rw [show e*4+e*2+1-2*low e (e*2) = 1 by unfold low; omega]
    simp only [List.range_one,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    unfold low
    omega
  have hW : W K (e*4+e*2) 0 = quad K^(e*3) := by
    rw [W,show east (e*4+e*2) 0 = e*3 by unfold east; omega,
      show west (e*4+e*2) 0 = e*3 by unfold west; omega,star_diag]
  rw [hl,List.map_singleton,List.sum_singleton,hW,hs.top] at h
  apply Polynomial.C_injective
  rw [map_one]
  apply mul_right_cancel₀ (pow_ne_zero (e*3) (quad_monic (K := K)).ne_zero)
  rw [one_mul,← h]

theorem Shape.expand [CharZero K] (h : Shape P e) :
    ∃ p : Row K, p (e*2) 0 = 1 ∧ P = plane e p (sites e) := by
  choose p hp using fun i => column (h.high i) (h.dvd i)
  refine ⟨p,top_column h (hp _),?_⟩
  rw [h.bound.expand_x,plane,sites,sum_flat,List.map_reverse,List.sum_reverse,range_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hp,map_list_sum,← List.sum_map_mul_left]
  simp only [List.map_map,Function.comp_def,term]

end J2.TriplePair392
