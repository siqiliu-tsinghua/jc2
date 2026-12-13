module

public import J2.Local.Pure

/-! # Eliminating integer translations in a bounded number of steps -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r s D c k a b d e l : ℕ} {z : K}

theorem Chart.move (h : Chart P Q r s D c k) (ha : 0 < a) (z : K) :
    Chart (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) r s D c k :=
  h.shift (by simp [shiftY,ha.ne']) (by simp [shiftY,x,y])

theorem Wide.after (h : Wide (front P k l b)) (hl : 0 < l) (hb : 0 < b)
    (hp : Bound (inward a 1) P (-((a:ℤ)*k))) (hm : MonoAt (front P k a 1) 0 k) :
    b*a < l := by
  by_contra! hle
  apply h.not_mono (i := 0) (j := k)
  apply monoAt_of_unique h.ne
  intro m hw
  have hh := inward_term hw
  have hy := inward_term_le hl hw
  have he : b*m 0 = l*(k-m 1) := by rw [Nat.mul_sub]; omega
  have hx : m 0 ≤ a*(k-m 1) := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [he,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hle
  have hh' := Nat.mul_le_mul_left a hy
  rw [Nat.mul_sub] at hx
  have h₀ := (mem_face_iff.mp hw).1
  have h₁ := hp _ h₀
  rw [wt_inward,one_mul] at h₁
  apply hm.eq
  exact mem_face_iff.mpr ⟨h₀,by rw [wt_inward,Nat.cast_one,one_mul]; omega⟩

theorem Split.after (t : Tie P Q r s k a 1) (h : Split P Q H r s k a 1)
    (hz : (col H).rootMultiplicity z = k)
    (t' : Tie (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) r s k l b) :
    b*a < l := by
  obtain ⟨α,β,hα,hβ,he,hf⟩ := h.powers
  have hm := h.translate hz
  rcases t'.wide with h₁|h₂
  · obtain ⟨hb,hh⟩ := shiftY_front t.first z
    apply h₁.after t'.ap t'.bp hb
    rw [hh,he,map_mul,map_pow,subst_C]
    simpa using (hm.pow r).C_mul hα
  · obtain ⟨hb,hh⟩ := shiftY_front t.second z
    apply h₂.after t'.ap t'.bp hb
    rw [hh,hf,map_mul,map_pow,subst_C]
    simpa using (hm.pow s).C_mul hβ

/-- Record the actual sequence of translations. This preserves the link
to the initial chart when a later proof needs more than numerical data. -/
inductive Shifts (r s c k : ℕ) (P Q : Plane K) : Plane K → Plane K → Prop where
  | refl : Shifts r s c k P Q P Q
  | push {U V H : Plane K} {a : ℕ} {z : K} :
      Shifts r s c k P Q U V → Tie U V r s k a 1 → a < c →
      Split U V H r s k a 1 → (col H).rootMultiplicity z = k →
      Shifts r s c k P Q (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V)

variable [CharZero K]

theorem Chart.resolve (h : Chart P Q r s D c k) :
    ∃ U V : Plane K, ∃ a b d e : ℕ,
      Shifts r s c k P Q U V ∧ Chart U V r s D c k ∧
      Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
       (e = (r+s)*d ∨ e < (r+s)*d ∧
         ∃ H : Plane K, Split U V H r s k a b ∧ ∀ z : K, (col H).rootMultiplicity z ≠ k) := by
  suffices ∀ {F G : Plane K}, Chart F G r s D c k → Shifts r s c k P Q F G →
      ∃ U V : Plane K, ∃ a b d e : ℕ,
        Shifts r s c k P Q U V ∧ Chart U V r s D c k ∧
        Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
         (e = (r+s)*d ∨ e < (r+s)*d ∧
           ∃ H : Plane K, Split U V H r s k a b ∧ ∀ z : K, (col H).rootMultiplicity z ≠ k)
    from this h .refl
  clear h
  intro U V h path
  obtain ⟨a,b,t⟩ := h.tie
  induction hn : (if b = 1 then c-a else 0) using Nat.strong_induction_on
      generalizing U V a b with
  | h n ih =>
    obtain ⟨d,e,u⟩ := h.cut t
    rcases u.bound.eq_or_lt with he|hlt
    · exact ⟨_,_,_,_,_,_,path,h,t,u,Or.inl he⟩
    obtain ⟨H,hH⟩ := h.split t u hlt
    by_cases hex : ∃ z : K, (col H).rootMultiplicity z = k
    · obtain ⟨z,hz⟩ := hex
      have hb := hH.integer t.bp t.coprime h.kp hz
      subst b
      simp only [ite_true] at hn
      have ha : a < c := by
        have hs := u.source
        have := u.ep
        omega
      have h' := h.move t.ap z
      obtain ⟨a',b',t'⟩ := h'.tie
      have hlt' := hH.after t hz t'
      apply ih (if b' = 1 then c-a' else 0) ?hlt' h' (path.push t ha hH hz) a' b' t' rfl
      split
      · subst b'; simp only [one_mul] at hlt'; omega
      · omega
    · exact ⟨_,_,_,_,_,_,path,h,t,u,Or.inr ⟨hlt,H,hH,not_exists.mp hex⟩⟩

end J2
