module

public import J2.Twin.Compare
public import J2.Poles.Cancel

/-! # First indices at which the small groups may contribute -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue
variable {K : Type*} [Field K] {P Q U V T G : Plane K} {f g : Polynomial K}
    {z α J v : K} {a b i d e k : ℕ}

theorem border_test (ha : 0 < a) (hb : 0 < b) (z α : K) (T G : Plane K) :
    border (test a b z α T G) = Polynomial.C ((border G).eval z) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [test]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j ih =>
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl|rfl
    · change border (test a b z α T (p*x K)) = Polynomial.C ((border (p*x K)).eval z)
      simp [test,hb.ne']
    · change border (test a b z α T (p*y K)) = Polynomial.C ((border (p*y K)).eval z)
      simp only [map_mul,ih,border_y,Polynomial.eval_mul,Polynomial.eval_X]
      simp [test,ha.ne',hb.ne',show 2*b ≠ 0 by omega]

namespace Side
variable [CharZero K] [IsAlgClosed K] (h : Side P Q f J d e)
include h

theorem delay (hz : f.rootMultiplicity z = k) (hk : d < e*k)
    (hs : Sieve.children 2 3 d e k (Sieve.survives 2 3 k) = false)
    (hc : a.Coprime b) (he : b*(5*d-e) = a*(5*k-1))
    (hi : b*i+a*(2*k-1) < a*(3*k)) (hn : a*(2*k)+(a*(3*k)+0+0) ≤ b*128) (G : Plane K) :
    Silent P (G*Q) 2 k 128 i z := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz hk).forced hs hc he
  obtain ⟨α,T,ht⟩ := path.carry
  intro v hv
  exact ht.early hv (Nat.mul_pos (by decide) h'.kp) t.ap t.bp t.first t.second
    (by rw [pow_zero]; exact one_dvd _) hi hn

end Side
namespace Side
variable [CharZero K] [IsAlgClosed K]

theorem half (h : Side P Q f J 15 9) (hc : ∀ z, f.rootMultiplicity z ≤ 2)
    (hv : Moment P Q G i v) (hi : i < 22) : v = 0 := by
  apply h.silent hv (by omega)
  intro z hz
  have := hc z
  rcases (show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 by omega) with h₁|h₂
  · rw [h₁]; exact h.light (by decide) (by omega) (by omega) _ _
  · rw [h₂]
    exact h.delay h₂ (by decide) (by decide +kernel) (by decide : Nat.Coprime 22 3)
      (by decide) (by omega) (by decide) _

theorem quarter (h : Side P Q f J 5 13) (hc : ∀ z, f.rootMultiplicity z ≤ 1)
    (hv : Moment P Q G i v) (hi : i < 6) : v = 0 := by
  apply h.silent hv (by omega)
  intro z hz
  have := hc z
  have h₁ : f.rootMultiplicity z = 1 := by omega
  rw [h₁]
  exact h.delay h₁ (by decide) (by decide +kernel) (by decide : Nat.Coprime 3 1)
    (by decide) (by omega) (by decide) _

end Side
namespace Side
variable [CharZero K] [IsAlgClosed K] (h : Side P Q f J 5 4)
include h

theorem double_delay (hz : f.rootMultiplicity z = 2) (hi : i < 7) (G : Plane K) :
    Silent P (G*Q) 2 2 128 i z :=
  h.delay hz (by decide) (by decide +kernel) (by decide : Nat.Coprime 7 3)
    (by decide) (by omega) (by decide) _

theorem late (hz : f.rootMultiplicity z = 3) (hz' : (border G).eval z = 0) :
    Silent P (G*Q) 2 3 128 6 z := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨α,T,ht⟩ := path.carry
  intro v hv
  apply ht.early hv (by decide) t.ap t.bp t.first t.second (d := 1) _ (by decide) (by decide)
  rw [pow_one]
  exact x_dvd (by rw [border_test t.ap t.bp,hz',map_zero])

theorem double_law (hz : f.rootMultiplicity z = 2) (hg : (border G).eval z = 1)
    (hv : Value (center z P) (center z (G*Q)) (2*2) 128 7 v) :
    9*v^3*amplitude f 2 z^2 = -(3*J) := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 7 3) (by decide)
  obtain ⟨α,T,ht⟩ := path.carry
  obtain ⟨g,he,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hf := t.endForm h' path h.first h.second (h.centered z) he (d := 1) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hh⟩ := ht.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) (by decide) (by decide) hf.da
  rw [border_test t.ap t.bp,hg,map_one,one_mul] at hh
  rw [amplitude_factor he]
  simpa using hf.double hn hd hr hh

end Side
end J2.Twin
