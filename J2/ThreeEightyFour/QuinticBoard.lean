module

public import J2.ThreeEightyFour.QuinticJac
public import J2.ThreeEightyFour.QuinticBalance
public import J2.ThreeEightyFour.QuinticAnchor

/-! # Normalized bracket, finite root approximations and the two odd entries -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

section
omit [CharZero K] [IsAlgClosed K]

def Slots (r : ℕ) (P : Plane K) : Prop :=
  ∀ {n t : ℕ}, entry P n t ≠ 0 → n ≤ 3*t ∧ 2*t ≤ 5*r+n ∧ t ≤ 3*r

structure Root (b : ℕ) (P T : Plane K) : Prop where
  unit : entry T 0 0 = 1
  small : ∀ {n t : ℕ}, 3*b < t → entry T n t = 0
  mask : ∀ {n t : ℕ}, 3*t < n+8*(b+1) → entry (P^b-T^5) n t = 0

structure Board (P Q : Plane K) (J : K) : Prop where
  nz : J ≠ 0
  eqn : bracket 5 6 P Q = MvPolynomial.C J*y K^27
  sp : Slots 5 P
  sq : Slots 6 Q
  p : entry P 0 0 = 1
  q : entry Q 0 0 = 1
  cleanP : entry P 5 15 = 0
  cleanQ : entry Q 1 3 = 0
  roots : ∀ b : ℕ, 1 ≤ b → b ≤ 4 → ∃ T, Root b P T
  anchor : entry P 3 1 = 0 → entry P 9 3 = 0 → False

private theorem scale (P Q : Plane K) (a c : K) :
    bracket 5 6 (MvPolynomial.C a*P) (MvPolynomial.C c*Q) =
      MvPolynomial.C (a*c)*bracket 5 6 P Q := by
  simp only [bracket,dy,radial,MvPolynomial.pderiv_C_mul,map_mul]
  ring

private theorem units {d : ℕ} (hp : Fits P (d+5*b)) (h : border P = X^d*f^b)
    (hf : f = X^5*G) (ha : a*G.coeff 0 = 1) :
    entry (MvPolynomial.C (a^b)*view (d+5*b) P) 0 0 = 1 := by
  have hu := coeff_X_pow_mul (G^b) (5*b) 0
  rw [zero_add] at hu
  rw [entry_scale,read hp (i := 0) (j := d+5*b) (by decide) (by omega),entry,
    ← border_coeff,h,hf,add_comm d,coeff_X_pow_mul,mul_pow,← pow_mul,
    hu,coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,← mul_pow,ha,one_pow]

private theorem slots {r : ℕ} (hp : Fits P (5*r)) (hl : Level (dir 1 1) P (8*r)) (a : K) :
    Slots r (MvPolynomial.C a*view (5*r) P) := by
  intro n t hn
  rw [entry_scale] at hn
  exact window (l := 3*r) hp (by rwa [show 5*r+3*r = 8*r by omega]) (right_ne_zero_of_mul hn)

end

theorem Parent.roots (h : Parent P Q f J) (hf : f = X^5*G) (ha : a*G.coeff 0 = 1)
    (b : ℕ) (hb : 1 ≤ b) (hu : b ≤ 4) :
    ∃ T, Root b (MvPolynomial.C (a^5)*view 25 P) T := by
  let d := if b = 1 then 5 else 6
  obtain ⟨T,ht,hl,hw,he⟩ := h.lift (d := d) hb (by unfold d;split <;> omega)
    (by unfold d;split <;> omega)
  refine ⟨MvPolynomial.C (a^b)*view (d+5*b) T,units hw ht hf ha,?_,?_⟩
  · intro n t h₁
    by_contra hn
    rw [entry_scale] at hn
    have hh := window (l := 3*b) hw (by rwa [show d+5*b+3*b = d+8*b by omega])
      (right_ne_zero_of_mul hn)
    omega
  · intro n t h₁
    have hp : Fits P 25 := h.hp
    have hu := hp.ypow_mul (5*d) b
    have hx : 5*d+b*25 = 5*(d+5*b) := by omega
    rw [hx] at hu
    have hm := mask (hu.sub (hw.inward_power 5)) he (t := t) (n := n) (by omega)
    have hz := weighted hp (5*d) b
    rw [hx] at hz
    rw [map_sub,hz,power hw] at hm
    rw [mul_pow,mul_pow,← map_pow MvPolynomial.C,← map_pow MvPolynomial.C,← pow_mul a,← pow_mul a,mul_comm b,
      ← mul_sub,entry_scale,hm,mul_zero]

theorem Parent.board (h : Parent P Q f J) :
    ∃ (U V : Plane K) (d : K), Board U V d := by
  obtain ⟨U,V,h,hp,hq⟩ := h.balance
  obtain ⟨G,hf,_,hn⟩ := h.factor
  let a := (G.coeff 0)⁻¹
  have ha : a*G.coeff 0 = 1 := inv_mul_cancel₀ hn
  have h₀ : a ≠ 0 := inv_ne_zero hn
  refine ⟨MvPolynomial.C (a^5)*view 25 U,MvPolynomial.C (a^6)*view 30 V,
    (a^5*a^6)*J,mul_ne_zero (by exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ h₀)) h.jn,
    ?_,slots (r := 5) h.hp h.lp _,slots (r := 6) h.hq h.lq _,?_,?_,?_,?_,
    h.roots hf ha,h.anchor _ (pow_ne_zero _ h₀)⟩
  · rw [scale,h.bracket_eq,← mul_assoc,← map_mul]
  · exact units (d := 0) (b := 5) h.hp (by simp [h.first]) hf ha
  · exact units (d := 0) (b := 6) h.hq (by simp [h.second]) hf ha
  · rw [entry_scale,read h.hp (i := 40) (j := 0) (by decide) (by decide),hp,mul_zero]
  · rw [entry_scale,read h.hq (i := 8) (j := 25) (by decide) (by decide),hq,mul_zero]

end J2.ThreeEightyFour.Quintic
