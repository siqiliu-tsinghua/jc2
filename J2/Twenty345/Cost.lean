module

public import J2.Twenty345.Local

/-! # Cost of a pair of weights at a marked root -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Minors
open scoped Classical

variable {K : Type*} {s t : Finset K} {z : K} {r q : Slot s t}

def step : Slot s t → ℕ :=
  Sum.elim (fun i => if i.val ∈ t then 6 else 7) (fun _ => 9)

def cost (z : K) (r : Slot s t) :=
  if z ∈ t then 6+3*depth z r else 7+4*depth z r

theorem step_le (r : Slot s t) : step r ≤ 9 := by
  cases r <;> simp [step]
  split <;> decide

theorem centre_mem (ht : t ⊆ s) (r : Slot s t) : centre r ∈ s := by
  cases r with
  | inl i => exact i.property
  | inr i => exact ht i.property

theorem cost_at (ht : t ⊆ s) (r : Slot s t) : cost (centre r) r = step r := by
  cases r with
  | inl i => simp [step,centre,cost,depth]
  | inr i => simp [step,centre,cost,depth,i.property,ht i.property]

theorem cost_off (hz : z ∈ s) (r : Slot s t) (hne : z ≠ centre r) :
    step r < cost z r := by
  cases r with
  | inl i =>
    have hm : z ∈ s.erase i.val := Finset.mem_erase.mpr ⟨hne,hz⟩
    simp only [step,cost,depth,Sum.elim_inl,ite_eq_left hm]
    split_ifs <;> decide
  | inr i =>
    by_cases he : z ∈ t
    · have hm : z ≠ i.val := hne
      simp [step,cost,depth,hm,hz,he]
    simp [step,cost,depth,hz,he]

theorem cost_le (ht : t ⊆ s) (hz : z ∈ s) (r : Slot s t) :
    step r ≤ cost z r := by
  by_cases he : z = centre r
  · rw [he,cost_at ht]
  exact (cost_off hz r he).le

theorem depth_pair (r q : Slot s t) (z : K) : depth z r+depth z q ≤ 4 :=
  Nat.add_le_add (depth_le z r) (depth_le z q)

theorem cost_pair (ht : t ⊆ s) (hz : z ∈ s) {i : ℕ} (h : 2*i ≤ step r+step q)
    (he : 2*i < step r+step q ∨ r ≠ q ∨ z ≠ centre r) :
    2*i < cost z r+cost z q := by
  have h₁ := cost_le ht hz r
  have h₂ := cost_le ht hz q
  by_cases h₃ : z = centre r
  · by_cases h₄ : z = centre q
    · rcases he with he|he|he
      · omega
      · have hx : step r+step q = 15 := by
          cases r with
          | inl a =>
            cases q with
            | inl b => exact (he (congrArg Sum.inl (Subtype.ext (h₃.symm.trans h₄)))).elim
            | inr b =>
              have ha : a.val ∈ t := (show b.val = a.val from h₄.symm.trans h₃) ▸ b.property
              simp [step,ha]
          | inr a =>
            cases q with
            | inr b => exact (he (congrArg Sum.inr (Subtype.ext (h₃.symm.trans h₄)))).elim
            | inl b =>
              have hb : b.val ∈ t := (show a.val = b.val from h₃.symm.trans h₄) ▸ a.property
              simp [step,hb]
        omega
      exact (he h₃).elim
    have := cost_off hz q h₄
    omega
  have := cost_off hz r h₃
  omega

theorem depth_self (r : Slot s t) :
    depth (centre r) r+depth (centre r) r ≤ if centre r ∈ t then 2 else 0 := by
  cases r with
  | inl i => simp [depth,centre]
  | inr i => by_cases hi : i.val ∈ s <;> simp [depth,centre,i.property,hi]

theorem sum_step (ht : t ⊆ s) :
    (∑ i : Slot s t, step i) = 15*t.card+7*(s.card-t.card) := by
  rw [Fintype.sum_sum_type]
  simp only [step,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul]
  change (∑ i ∈ s.attach, if i.val ∈ t then (6:ℕ) else 7) + _ = _
  rw [Finset.sum_attach s (fun i => if i ∈ t then (6:ℕ) else 7)]
  rw [← Finset.sum_sdiff ht]
  have hl : (∑ i ∈ t, if i ∈ t then (6:ℕ) else 7) = t.card*6 := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  have hr : (∑ i ∈ s \ t, if i ∈ t then (6:ℕ) else 7) = (s.card-t.card)*7 := by
    rw [← Finset.card_sdiff_of_subset ht,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  rw [hl,hr]
  omega

end J2.Twenty345
