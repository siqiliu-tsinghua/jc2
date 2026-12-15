module

public import J2.LightEight.Fraction
public import J2.DoubleSeven.Group

/-! # The first inverse-power coefficient is common to all eight roots -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}

def turn (z : K) (P : Plane K) := reindex (inward 1 1) (-8) 1 (center z P)

structure Full (P : Plane K) (z : K) : Prop where
  order : (border P).rootMultiplicity z = 8
  bound : Bound (inward 1 1) (center z P) (-8)

omit [CharZero K] [IsAlgClosed K] in
theorem full_bound (h : (border P).rootMultiplicity z = 8) :
    Bound (inward 1 8) (center z P) (-8) := by
  have hs := start_at h (by decide)
  intro d hd
  rw [wt_inward]
  by_cases hv : d 0 = 0
  · have := hs.le hd hv
    omega
  · omega

omit [CharZero K] [IsAlgClosed K] in
theorem Full.degree (h : Full P z) : (border (turn z P)).natDegree = 8 := by
  have hs := start_at h.order (by decide)
  simpa [turn] using hs.column_degree (a := 1) (b := 1) (by decide) (by decide) (by
    simpa using h.bound)

theorem single (h : Outer P Q R f J) (hg : DiagonalGroup P 8 32 2 (X-C w)) :
    Full (DoubleSeven.along P 32) w := by
  have hd := hg.degree
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (border (DoubleSeven.along P 32))
    (by rw [degree_eq_natDegree (show border (DoubleSeven.along P 32) ≠ 0 by
          intro h; rw [h,natDegree_zero] at hd; omega),hd]; decide)
  have hn := (rootMultiplicity_pos (show border (DoubleSeven.along P 32) ≠ 0 by
    intro h; rw [h,natDegree_zero] at hd; omega)).mpr hz
  obtain ⟨m,hm,hmt,_,_,hb⟩ := hg.local_bound z _ hn rfl
  have hz' := (rootMultiplicity_pos (X_sub_C_ne_zero _)).mp (hm.trans_le hmt)
  simp only [IsRoot.def,eval_sub,eval_X,eval_C,sub_eq_zero] at hz'
  subst z
  classical
  rw [rootMultiplicity_X_sub_C,ite_eq_left rfl] at hmt
  have h₀ : (border (DoubleSeven.along P 32)).rootMultiplicity w = 8 := by
    have hh := (order_le_degree (border (DoubleSeven.along P 32)) w).trans_eq hd
    have hp := h.axis_orders hg.toAxial (by decide) w
    omega
  rw [h₀,show m = 1 by omega] at hb
  exact ⟨h₀,by simpa using hb⟩

theorem first (h : Outer P Q R f J) (hg : DiagonalGroup P 8 32 2 (X-C w))
    (t : Full (DoubleSeven.along P 32) w) :
    ∃ κ : K, (border (turn w (DoubleSeven.along P 32))).rootMultiplicity κ = 8 := by
  obtain ⟨hb,he,hs⟩ := hg.centered t.order
  have ht := hs.top (a := 1) (b := 1) (by simpa using t.bound)
  have hd := t.degree
  obtain ⟨κ,hκ⟩ := IsAlgClosed.exists_root (border (turn w (DoubleSeven.along P 32)))
    (by rw [degree_eq_natDegree (show border (turn w (DoubleSeven.along P 32)) ≠ 0 by
          intro h; rw [h,natDegree_zero] at hd; omega),hd]; decide)
  have hn := (rootMultiplicity_pos (show border (turn w (DoubleSeven.along P 32)) ≠ 0 by
    intro h; rw [h,natDegree_zero] at hd; omega)).mpr hκ
  have hm := (order_le_degree (border (turn w (DoubleSeven.along P 32))) κ).trans_eq hd
  refine ⟨κ,?_⟩
  have h₀ : 8 ∣ (border (turn w (DoubleSeven.along P 32))).rootMultiplicity κ := by
    rw [he] at ht
    obtain ⟨hv,hf⟩ := hb.reverse_face ht (by decide)
    have ho := (h.right_shifted w).orders (by decide) (by decide) hv κ
    rw [hf] at ho
    rw [turn,t.bound.border_reindex,he]
    exact ho
  omega

end J2.LightEight
