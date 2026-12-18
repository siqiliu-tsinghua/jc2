module

public import J2.Cubic90.Five
public import J2.Cubic90.Curve
public import J2.Cubic90.Eight
public import J2.AxisFour.Axis
public import J2.Approx.DoubleTerm

/-! # On the original sixfold fibre the residue has exact order forty -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

abbrev pull (P : Plane K) (k : ℕ) := reindex (J2.mixed 10 3) (↑(10*k:ℕ)) 1 P

theorem original (hp : Bound (J2.mixed 10 3) P (↑(10*k:ℕ))) :
    Bound (inward (↑(10:ℕ)) (↑(1:ℕ))) (pull P k) (-((↑(10:ℕ):ℤ)*↑k)) := by
  simpa [pull] using Cover.original_bound (u := 10) (v := 3) hp (1:K)

theorem identify (hp : Bound (J2.mixed 10 3) P (↑(10*k:ℕ)))
    (hs : Starts (pull P k) k) (hd : (border P).natDegree = k) :
    initialCol (pull P k) 10 1 k = border P := by
  have hb := original hp
  have hm : (initialCol (pull P k) 10 1 k).natDegree = k :=
    hs.column_degree (by decide) (by decide) hb
  ext j
  rcases le_or_gt j k with hj|hj
  · rw [hb.initial_entry (by decide) (i := 10*(k-j)) (by omega)]
    exact AxisFour.coefficient (u := 10) (v := 3) hp (by decide) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (hm.trans_lt hj),coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)]

variable [CharZero K] [IsAlgClosed K]

theorem signal (h : Data90 (pull P 6) (pull Q 9) R f J)
    (hp : Bound (J2.mixed 10 3) P (↑(10*6:ℕ))) (hq : Bound (J2.mixed 10 3) Q (↑(10*9:ℕ)))
    (hr : AxisFour.Regular (border P) (border Q))
    (ho : f.rootMultiplicity 0 = 3) (hz : f.rootMultiplicity z = 8)
    {W : K[X]} (hW : W.degree < 6) (hw : W.coeff 5 = 0) (hd : border P ∣ border Q-W) : False := by
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := 0) (by omega) (by omega)
  have he := AxisFour.last hi (u := 10) rfl (by decide) (by decide) ho (z := z)
    (by rw [hz]; decide)
  subst i
  obtain ⟨F,G,hF,hG,_⟩ := hi.witness
  refine necessary (AxisFour.degree (n := 2) (D₀ := 30) hp (by decide) (by decide)
    rfl h.monic.ne_zero ho h.first) (AxisFour.degree (n := 3) (D₀ := 30) hq (by decide)
    (by decide) rfl h.monic.ne_zero ho h.second) hr hF ?_ ?_ hd
  · obtain ⟨hb,ht⟩ := hF.global (D := 30) hp hq 1
    change CommonRow.First (F 30 (reindex _ _ _ P) (reindex _ _ _ Q)) _ G at hG
    rw [← ht] at hG
    exact AxisFour.upper hb (by decide) (fun _ _ hn => hG.min hn) (by decide)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases (show j = 5 ∨ 6 ≤ j by omega) with rfl|hj'
  · exact hw
  exact (degree_lt_iff_coeff_zero W 6).mp hW j hj'

end J2.Cubic90
