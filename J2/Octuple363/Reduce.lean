module

public import J2.Octuple363.Scheme
public import J2.Good.Polynomial

/-! # Reduction of the finite chart at an integral specialization -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {T U : Charts K} {u v : K}

open Good IsLocalRing
variable {A : ValuationSubring K} {R : Charts (ResidueField A)}


def RedChart (A : ValuationSubring K) (T : Charts K) (R : Charts (ResidueField A)) : Prop :=
  ∀ t k m, m ≤ 6 → Red A (T t k m) (R t k m)

theorem RedChart.row (h : RedChart A T R) (a b k : ℕ) (hm : m ≤ 6) :
    Red A (productRow (T a) (T b) k m) (productRow (R a) (R b) k m) := by
  unfold productRow Fold.row Fold.coeffs
  refine Fold.red_range fun i _ => Fold.red_range fun j hj => ?_
  exact ((Red.int A _).mul (h a i j (by omega))).mul (h b _ _ (by omega))

theorem RedChart.transfer (h : RedChart A T R) (g : Scheme T) : Scheme R := by
  refine ⟨(h _ _ _ (by decide)).eq (Red.one _) g.first,
    (h _ _ _ (by decide)).eq (Red.one _) g.second,?_,?_,?_,?_,?_⟩
  · intro t k m hm hn
    exact g.sparse _ _ _ hm ((h _ _ _ hm).ne hn)
  · intro k m hm hn
    exact Fold.row_reduce (fun i j hj => h 0 i j (hj.trans hm))
      (fun i j hj => h 1 i j (hj.trans hm)) (g.jac k m hm hn)
  · intro t ht hu k m hc
    exact (h _ _ _ hc.2.1).eq (h.row _ _ _ hc.2.1) (g.link _ ht hu _ _ hc)
  · intro n hl hu k m hc
    exact (h _ _ _ hc.2.1).eq (h.row _ _ _ hc.2.1) (g.divide _ hl hu _ _ hc)
  rcases g.laws with he|he|⟨he,hq⟩
  · left; exact (h _ _ _ (by decide)).eq (Red.zero _) he
  · right; left; exact (h _ _ _ (by decide)).eq (Red.zero _) he
  right; right; constructor
  · intro n hl hu
    exact (h _ _ _ (by omega)).eq (Red.zero _) (he n hl hu)
  intro n hl hu
  exact ((h _ _ _ (by omega)).add ((h _ _ _ (by decide)).mul (h _ _ _ (by omega)))).eq
    (Red.zero _) (hq n hl hu)

end J2.Octuple363
