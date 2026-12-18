module

public import J2.Fourteen360.Dilation
public import J2.Good.Polynomial

/-! # Specialization of the finite equations at a valuation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Good IsLocalRing

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

variable {A : ValuationSubring K} {U V : Series (ResidueField A)} {D : ResidueField A}

abbrev Reads (A : ValuationSubring K) (F : Series K) (U : Series (ResidueField A)) :=
  ∀ i m, m ≤ 8 → Red A (F i m) (U i m)

private theorem red_conv {p q : ℕ → K} {u v : ℕ → ResidueField A}
    (hp : ∀ i, i ≤ 8 → Red A (p i) (u i)) (hq : ∀ i, i ≤ 8 → Red A (q i) (v i))
    (m : ℕ) (hm : m ≤ 8) : Red A (conv p q m) (conv u v m) :=
  red_range fun i hi => (hp i (hi.trans hm)).mul (hq _ ((Nat.sub_le m i).trans hm))

private theorem red_undo {p : ℕ → K} {u : ℕ → ResidueField A} (hd : Red A L D)
    (hp : ∀ i, i ≤ 8 → Red A (p i) (u i)) (m : ℕ) (hm : m ≤ 8) :
    Red A (undo L p m) (undo D u m) := by
  induction m with
  | zero => exact hp _ hm
  | succ m ih => exact (hp _ hm).sub (hd.mul (ih (by omega)))

private theorem red_row (hf : Reads A F U) (hg : Reads A G V) (w : Kernel ℤ)
    (k m : ℕ) (hm : m ≤ 8) :
    Red A (Fold.row F G (coeffs w) k m) (Fold.row U V (coeffs w) k m) := by
  refine red_range fun i _ => red_range fun j hj => ?_
  exact (((Red.int A _).mul (hf i j (hj.trans hm))).mul (hg _ _ ((Nat.sub_le m j).trans hm)))

private theorem red_left (hf : Reads A F U) (hg : Reads A G V) (hd : Red A L D)
    (k m : ℕ) (hm : m ≤ 8) :
    Red A (leftSide F G L k m) (leftSide U V D k m) := by
  refine (red_row hf hg _ _ _ hm).add (hd.mul ?_)
  cases m with
  | zero => exact Red.zero _
  | succ m => exact red_row hf hg _ _ _ (by omega)

private theorem red_right (hf : Reads A F U) (hg : Reads A G V) (hd : Red A L D)
    (k m : ℕ) : Red A (rightSide F G L k m) (rightSide U V D k m) := by
  unfold rightSide
  split
  · exact ((((Red.ofNat A 3).mul (hf 4 0 (by decide))).mul (hg 7 0 (by decide))).mul
      (Red.nat A _)).mul (hd.pow _)
  exact Red.zero _

private theorem red_second (hf : Reads A F U) (m : ℕ) (hm : m ≤ 8) :
    Red A (second F m) (second U m) :=
  (((Red.ofNat A 12).mul (hf 2 _ hm)).mul (hf 0 0 (by decide))).sub
    ((Red.ofNat A 5).mul (red_conv (hf 1) (hf 1) _ hm))

private theorem red_third (hf : Reads A F U) (m : ℕ) (hm : m ≤ 8) :
    Red A (third F m) (third U m) :=
  ((((Red.ofNat A 27).mul (hf 3 _ hm)).mul ((hf 0 0 (by decide)).pow 2)).sub
    (((Red.ofNat A 18).mul (red_conv (hf 1) (hf 2) _ hm)).mul (hf 0 0 (by decide)))).add
    ((Red.ofNat A 5).mul (red_conv (red_conv (hf 1) (hf 1)) (hf 1) _ hm))

theorem Rows.red (h : Rows F G L) (hf : Reads A F U) (hg : Reads A G V)
    (hd : Red A L D) : Rows U V D :=
  ⟨fun k m hm hn => h.first k m hm ((hf k m hm).ne hn),
    fun k m hm hn => h.second k m hm ((hg k m hm).ne hn),
    fun k m hk hm => (red_left hf hg hd k m hm).eq (red_right hf hg hd k m) (h.jac k m hk hm),
    fun m hi hm => (red_second hf m hm).eq (Red.zero _) (h.quadratic m hi hm),
    fun m hi hm => (red_undo hd (red_undo hd (red_third hf)) m hm).eq
      (Red.zero _) (h.cubic m hi hm)⟩

end J2.Fourteen360
