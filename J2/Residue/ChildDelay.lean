module

public import J2.Residue.Descend
public import J2.Residue.Multiplier
public import J2.Poles.Gather

/-! # A weighted vanishing test at all roots of a split -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G H : Plane K} {z v : K}
    {r s D c m a b d e i j k N : ℕ}

theorem Chart.delay (h : Chart (center z P) (center z Q) r s D c k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) < a*(s*k)) (hn : a*(r*k)+a*(s*k) ≤ b*N) (G : Plane K) :
    Silent P (G*Q) r k N i z := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  obtain ⟨α,T,ht⟩ := path.carry
  intro w hw
  exact ht.early hw (Nat.mul_pos h.rp h.kp) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero]; exact one_dvd _) hi (by omega)

/-- A uniform test at the children of a genuine split. Only heavy roots
require local charts. For light roots the divisible source suffices. -/
theorem Chart.after_split (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (f : Split P Q H r s k a b)
    (hv : AtIndex (focus a b (r*k) P) (G*focus a b (s*k) Q) (r*k) N i v)
    (hn : i+2*(r*d) < N)
    (hs : ∀ z : K, ∀ m : ℕ, 0 < m → (col H).rootMultiplicity z = m →
      (e*m ≤ d ∧ ((↑(r*d:ℕ):ℤ)+i-↑(s*d:ℕ))*↑(r*m:ℕ) < ↑(r*d:ℕ)) ∨
      (d < e*m ∧ ∃ a b : ℕ,
        Sieve.children r s d e m (Sieve.survives r s m) = false ∧
        a.Coprime b ∧ b*((r+s)*d-e) = a*((r+s)*m-1) ∧
        b*i+a*(r*m-1) < a*(s*m) ∧ a*(r*m)+a*(s*m) ≤ b*N)) : v = 0 := by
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
  rcases hs z _ (Nat.pos_of_mul_pos_left hl) rfl with ⟨hd,hi⟩|⟨hd,A,B,h₁,h₂,h₃,h₄,h₅⟩
  · obtain ⟨J,_,hej⟩ := Cluster.source h t u
    have hj : Source (focus a b (r*k) P) (focus a b (s*k) Q) (r*d) (s*d) e := by
      refine ⟨J,?_⟩
      rw [← Nat.cast_add,← add_mul,← Nat.cast_sub u.bound,Int.toNat_natCast,hej]
    apply hi.not_ge
    apply hU.power_weight hl hW hn hw ((hj.multiple G).centered z)
    rw [← Nat.cast_mul,mul_left_comm e r]
    exact_mod_cast Nat.mul_le_mul_left r hd
  apply hw
  have hc : Chart (center z (focus a b (r*k) P)) (center z (focus a b (s*k) Q))
      r s d e (col H |>.rootMultiplicity z) := h.child t u f z rfl hd
  exact hc.delay h₁ h₂ h₃ h₄ h₅ G _ ⟨_,_,hU,hW,rfl⟩

end J2
