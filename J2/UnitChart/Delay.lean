module

public import J2.UnitChart.Choices
public import J2.Residue.ChildDelay

/-! # Vanishing of weighted moments after a split with only heavy roots -/

@[expose] public section
noncomputable section
namespace J2.UnitChart
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V H : Plane K} {r s D c k a b d e l : ℕ}
variable [CharZero K] [IsAlgClosed K] {G : Plane K} {i N : ℕ} {z v : K}

theorem delay (h : UnitChart (center z P) (center z Q) r s D c k)
    (hs : possible r s D c k = [])
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) < a*(s*k)) (hn : a*(r*k)+a*(s*k) ≤ b*N) (G : Plane K) :
    Silent P (G*Q) r k N i z := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  obtain ⟨α,T,ht⟩ := path.carry
  intro w hw
  exact ht.early hw (Nat.mul_pos h.rp h.kp) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero]; exact one_dvd _) hi (by omega)

theorem after_split (h : UnitChart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (f : Split P Q H r s k a b)
    (hv : AtIndex (focus a b (r*k) P) (G*focus a b (s*k) Q) (r*k) N i v)
    (hi : i < N)
    (hs : ∀ z : K, ∀ m : ℕ, 0 < m → (col H).rootMultiplicity z = m →
      d < e*m ∧ ∃ a b : ℕ, possible r s d e m = [] ∧
        a.Coprime b ∧ b*((r+s)*d-e) = a*((r+s)*m-1) ∧
        b*i+a*(r*m-1) < a*(s*m) ∧ a*(r*m)+a*(s*m) ≤ b*N) : v = 0 := by
  obtain ⟨B,R,hB,rfl⟩ := hv
  by_contra hx
  obtain ⟨z,l,U,W,hl,_,he,hU,hW,hw⟩ :=
    hB.pole (Nat.mul_pos h.rp h.kp) (by omega : i < N) hx
  obtain ⟨α,_,hα,_,hf,_⟩ := f.powers
  have hh := f.col_ne t.bp
  rw [focus,t.first.border_reindex] at he
  change (col (front _ _ _ _)).rootMultiplicity z = _ at he
  rw [hf,map_mul,col_C,map_pow,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero r hh)),
    rootMultiplicity_C,zero_add,order_pow hh] at he
  subst l
  obtain ⟨hd,A,B,h₁,h₂,h₃,h₄,h₅⟩ := hs z _ (Nat.pos_of_mul_pos_left hl) rfl
  apply hw
  have hc : UnitChart (center z (focus a b (r*k) P)) (center z (focus a b (s*k) Q))
      r s d e (col H |>.rootMultiplicity z) := h.child t u f z rfl hd
  exact hc.delay h₁ h₂ h₃ h₄ h₅ G _ ⟨_,_,hU,hW,rfl⟩

end J2.UnitChart
