module

public import J2.MixedRows.Third
public import J2.FiveRows.Reduction

/-! # Reducing all moment and bracket equations with their sources -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {a : K}
variable {V : Board (ResidueField O)}

open FiveRows (red_convolution)

def RedBoard (O : ValuationSubring K) (T : Board K) (V : Board (ResidueField O)) : Prop :=
  ∀ r k m, Low r m → Red O (T r k m) (V r k m)

theorem RedBoard.through (g : RedBoard O T V) (r : ℕ) (hm : Low r m) :
    ∀ i j, j ≤ m → Red O (T r i j) (V r i j) := fun i j hj => g r i j (fun he => hj.trans (hm he))

theorem RedBoard.sq (g : RedBoard O T V) (r : ℕ) (hm : Low r m) :
    Red O (FiveTable.square (T r) k m) (FiveTable.square (V r) k m) :=
  red_convolution (g.through r hm) (g.through r hm)

theorem RedBoard.cube (g : RedBoard O T V) :
    Red O (MixedRows.cube (T 8) k m) (MixedRows.cube (V 8) k m) :=
  red_convolution (fun i j _ => g.sq 8 (fun he => by contradiction)) (g.through 8 (by simp [Low]))

theorem Rows.reduce (h : Rows T) (g : RedBoard O T V) : Rows V := by
  refine ⟨fun r k m hm hn => h.sparse _ _ _ hm ((g r k m hm).ne hn),?_,?_,?_,?_,?_⟩
  · intro k m
    apply Red.eq (red_convolution (g.through 8 (by simp [Low])) (g.through 9 (by simp [Low])))
      _ (h.fg k m)
    split
    · exact g 0 0 6 (by simp [Low])
    exact Red.zero O
  · intro k m hm
    apply Red.eq (red_convolution (g.through 8 (by simp [Low])) (g.through 10 (fun _ => hm)))
      _ (h.fd k m hm)
    split
    · exact (Red.ofNat O 2).mul (g 9 _ _ (by simp [Low]))
    exact Red.zero O
  · intro k m hm
    apply Red.eq (red_convolution (g.through 9 (by simp [Low])) (g.through 10 (fun _ => hm)))
      _ (h.gd k m hm)
    split
    · exact (Red.ofNat O 3).mul (g.sq 8 (by simp [Low]))
    exact Red.zero O
  · exact (g.sq 9 (by simp [Low])).eq g.cube h.top
  intro r hr hr' k m hp
  exact row_reduce (g.through r (by unfold Low; omega)) (g.through 8 (by simp [Low]))
    (h.moments _ hr hr' k m hp)

structure Reduced (T : Board K) : Prop extends Rows T where
  corner : ∀ r k, T r k 0 = start r k
  alive : ∃ r k m, 0 < m ∧ Low r m ∧ T r k m ≠ 0

end J2.MixedRows
