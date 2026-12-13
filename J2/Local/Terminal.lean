module

public import J2.Local.Tree
public import J2.Local.Column

/-! # Taking a forced terminal branch while retaining the polynomial witnesses -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q U V : Plane K} {r s D c k a b d e : ℕ}

theorem Shifts.border_eq (h : Shifts r s c k P Q U V) :
    border U = border P ∧ border V = border Q := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ _ _ ih =>
    rw [border_subst,border_subst,ih.1,ih.2]
    simp [shiftY,t.ap.ne']

theorem Shifts.bounds (h : Shifts r s c k P Q U V)
    {w : Weight} {R S : ℤ} (hw : ∀ n : ℕ, 0 < n → n < c → (n:ℤ)*w 0 ≤ w 1)
    (hp : Bound w P R) (hq : Bound w Q S) : Bound w U R ∧ Bound w V S := by
  induction h with
  | refl => exact ⟨hp,hq⟩
  | push _ t ha _ _ ih =>
    exact ⟨ih.1.subst (bound_x _ _) (bound_shiftY (hw _ t.ap ha) _),
           ih.2.subst (bound_x _ _) (bound_shiftY (hw _ t.ap ha) _)⟩

theorem Chart.terminal [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hn : Sieve.children r s D c k (Sieve.survives r s k) = false) :
    ∃ U V : Plane K, ∃ a b d e : ℕ, Shifts r s c k P Q U V ∧
      Chart U V r s D c k ∧ Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
      e = (r+s)*d ∧ (b ∣ r ∨ b ∣ s) := by
  obtain ⟨U,V,a,b,d,e,p,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact ⟨U,V,a,b,d,e,p,h',t,u,he,h'.critical t u he⟩
  · obtain ⟨z,l,w,_,h₁⟩ := h'.descend t u hlt hH hm
    have hf := w.accept (h₁.survives w.smaller.le)
    rw [hn] at hf
    contradiction

theorem reduced_unique {a b m n : ℕ} (ha : 0 < a)
    (hc : Nat.Coprime a b) (hd : Nat.Coprime m n) (he : b*m = a*n) :
    a = m ∧ b = n := by
  have h₁ : a ∣ m := hc.dvd_of_dvd_mul_left ⟨n,he⟩
  have h₂ : m ∣ a := hd.dvd_of_dvd_mul_right ⟨b,he.symm.trans (mul_comm _ _)⟩
  have eq := Nat.dvd_antisymm h₁ h₂
  subst m
  rw [mul_comm b] at he
  exact ⟨rfl,Nat.mul_left_cancel ha he⟩

end J2
