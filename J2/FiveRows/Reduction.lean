module

public import J2.FiveRows.Third

/-! # The source terms and all clipped rows commute with specialization -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}
variable {V : Board (ResidueField O)} {F G : Series K}
    {B D : Series (ResidueField O)} {w : Fold.Kernel ℤ}

theorem red_convolution
    (hf : ∀ i j, j ≤ m → Red O (F i j) (B i j))
    (hg : ∀ i j, j ≤ m → Red O (G i j) (D i j)) :
    Red O (Fold.row F G (coeffs w) k m) (Fold.row B D (coeffs w) k m) := by
  refine red_range fun i _ => red_range fun j hj => ?_
  exact (((Red.int O _).mul (hf i j hj)).mul (hg _ _ (Nat.sub_le m j)))

def RedBoard (O : ValuationSubring K) (T : Board K) (V : Board (ResidueField O)) : Prop :=
  ∀ r k m, m ≤ limit r → Red O (T r k m) (V r k m)

theorem RedBoard.through (g : RedBoard O T V) (r : ℕ) (hm : m ≤ limit r) :
    ∀ i j, j ≤ m → Red O (T r i j) (V r i j) := fun i j hj => g r i j (hj.trans hm)

theorem Rows.reduce (h : Rows T) (g : RedBoard O T V) : Rows V := by
  have h6 : limit 6 = 9 := rfl
  have h7 : limit 7 = 9 := rfl
  refine ⟨fun r k m hm hn => h.sparse _ _ _ hm ((g r k m hm).ne hn),?_,?_,?_,?_,?_⟩
  · intro k m hm
    apply Red.eq (red_convolution (g.through 6 hm) (g.through 7 hm)) _ (h.fg k m hm)
    split
    · exact g 0 0 6 (by decide)
    exact Red.zero O
  · intro k m hm
    apply Red.eq (red_convolution (g.through 6 (by omega)) (g.through 8 hm)) _ (h.fd k m hm)
    split
    · exact (Red.ofNat O 2).mul (g 7 _ _ (by omega))
    exact Red.zero O
  · intro k m hm
    apply Red.eq (red_convolution (g.through 7 (by omega)) (g.through 8 hm)) _ (h.gd k m hm)
    split
    · exact (Red.ofNat O 3).mul (red_convolution (g.through 6 (by omega)) (g.through 6 (by omega)))
    exact Red.zero O
  · intro k m hm
    exact (red_convolution (g.through 5 hm) (g.through 5 hm)).eq
      (g 6 _ _ (by omega)) (h.sq k m hm)
  intro r hr hr' k m hk hm hp
  have hh : limit r = 6 := by unfold limit; split_ifs <;> omega
  exact row_reduce (g.through r (by omega)) (g.through 6 (by omega))
    (h.moments _ hr hr' k m hk hm hp)

structure Reduced (T : Board K) : Prop extends Rows T where
  corner : ∀ r k, T r k 0 = start r k
  alive : ∃ r k m, 0 < m ∧ m ≤ limit r ∧ T r k m ≠ 0

end J2.FiveRows
