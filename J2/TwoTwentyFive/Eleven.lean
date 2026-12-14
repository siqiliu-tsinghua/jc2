module

public import J2.Poles.SparseGap
public import J2.Residue.SingleFace
public import J2.Path.SingleOrbit
public import J2.Residue.Select

/-! # An elevenfold point with terminal slope four thirds -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L W : Plane K} {z J : K} {f : Polynomial K} {B : ℕ}

theorem eleven_value {j : ℕ} {v : K} (h : Chart P Q 2 3 15 3 11)
    (hv : Value P Q 22 120 j v) : (j < 16 → v = 0) ∧ (j = 16 → v ≠ 0) := by
  obtain ⟨U,V,path,h',t⟩ := h.forced
    (by decide +kernel) (by decide : Nat.Coprime 4 3) rfl
  constructor
  · intro hj
    exact (hv.shifts (by decide) path).early (by decide) t.ap t.bp
      t.first t.second (by omega) (by decide)
  rintro rfl rfl
  refine h'.no_sparse_gap t (d := 1) rfl (by decide) rfl (l := 7) (by decide)
    (by decide) (by decide) ?_ rfl (by decide) (hv.shifts (by decide) path)
  intro j hj hk
  interval_cases j <;> decide

theorem eleven (h : Face 2 3 15 3 B P Q f J) (hw : Piece P Q L W (2*B) 120)
    (hl : border L = border P) (hb : 11 < B)
    (hz : f.rootMultiplicity z = 11) (ho : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 4) :
    (∀ j < 16, entry W j (2*B-1) = 0) ∧ entry W 16 (2*B-1) ≠ 0 := by
  have he : (border L).rootMultiplicity z = 22 := by
    rw [hl,h.first,order_pow h.monic.ne_zero,hz]
  have hv (j : ℕ) (hj : j ≤ 16) :
      Value (center z P) (center z Q) 22 120 j (entry W j (2*B-1)) := by
    refine hw.select he (by decide) (by omega) (by omega) h.source ?_
    intro t ht _
    rw [hl,h.first,order_pow h.monic.ne_zero]
    have := ho t ht
    constructor
    · omega
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (↑(2*15:ℕ):ℤ)+j-↑(3*15:ℕ) ≤ 1 by omega) (Int.natCast_nonneg _))
    omega
  have hc := h.chart hz (by decide)
  exact ⟨fun j hj => (eleven_value hc (hv j hj.le)).1 hj,
    (eleven_value hc (hv 16 le_rfl)).2 rfl⟩

theorem eighth (h : Branch P Q H z 75 2 3 45 15 4 1 15 3 11)
    (hc : Centered P Q 2 3 60 15 45) : False := by
  obtain ⟨T,ht⟩ := hc.toNormal.horizontal_data
  obtain ⟨hz,_⟩ := h.single_orbit (l := 5) (by decide) (by decide +kernel)
  apply h.single_face ht (ht.only_center hc (by decide)) (by decide)
    (show 16 < 120 by decide) (e := 19) rfl (w := 4) (by decide) (by decide) (by decide)
  intro U V S R J h' hw hl
  apply eleven h' hw hl (by decide) hz
  intro t hn
  have := Cover.two_orders h'.monic.ne_zero hn
  rw [h'.degree,hz] at this
  omega

end J2.TwoTwentyFive
