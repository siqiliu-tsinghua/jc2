module

public import J2.TwoFiftyTwo.Twenty.Certificate

/-! # Incompatibility of the mother clock and the heavy orbit -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles Cluster Opposite GD Check

variable {K : Type*} [Field K] [CharZero K] {a b c d e f θ y p q : K}

namespace Certificate

theorem angle (h : Angle θ y p q) (hs : 26*θ = 7+4*a) : Horner.val a law = 0 := by
  let σ : ℕ → K
    | 2 => a
    | 17 => y
    | 19 => p
    | 23 => q
    | _ => 0
  have h2 : value σ 2 = a := value_prime σ (by decide : Nat.Prime 2)
  have h17 : value σ 17 = y := value_prime σ (by decide : Nat.Prime 17)
  have h19 : value σ 19 = p := value_prime σ (by decide : Nat.Prime 19)
  have h23 : value σ 23 = q := value_prime σ (by decide : Nat.Prime 23)
  have hh : Zeroes σ angular := by
    intro r hr
    simp only [angular,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · rw [Horner.encode_eval,h17]
      exact h.quintic
    · rw [Horner.linear_eval,h17,h19]
      exact h.sixth
    · rw [Horner.linear_eval,h17,h23]
      exact h.seventh
    · simp only [Check.eval,value_mul,h2,h17,h19,h23]
      norm_num
      have ht := h.condition
      unfold obstruction at ht
      linear_combination 26*ht+(44*(y*q-p^2)+14*(y*p-y*q))*hs
  have hv := hh.identity angle_identity
  rwa [Horner.encode_eval,h2] at hv

theorem impossible (h : Equations a b c d e f) (hl : Horner.val a law = 0) : False := by
  let σ : ℕ → K
    | 2 => a
    | 3 => b
    | 5 => c
    | 7 => d
    | 11 => e
    | 13 => f
    | _ => 0
  have h2 : value σ 2 = a := value_prime σ (by decide : Nat.Prime 2)
  have h3 : value σ 3 = b := value_prime σ (by decide : Nat.Prime 3)
  have h5 : value σ 5 = c := value_prime σ (by decide : Nat.Prime 5)
  have h7 : value σ 7 = d := value_prime σ (by decide : Nat.Prime 7)
  have h11 : value σ 11 = e := value_prime σ (by decide : Nat.Prime 11)
  have h13 : value σ 13 = f := value_prime σ (by decide : Nat.Prime 13)
  have hh : Zeroes σ mother := by
    intro r hr
    simp only [mother,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    case inr.inr.inr.inr.inr.inr => rw [Horner.encode_eval,h2,hl]
    all_goals simp only [Check.eval,value_one,value_mul,h2,h3,h5,h7,h11,h13]
    all_goals norm_num
    · linear_combination h.first
    · linear_combination h.second
    · linear_combination h.third
    · linear_combination h.fourth
    · linear_combination h.fifth
    · linear_combination h.sixth
  have hv := hh.identity mother_identity
  simp [Check.eval,value_one] at hv

end Certificate

variable [IsAlgClosed K] {P Q H : Plane K} {L : Polynomial K} {B δ J z : K}

theorem Frame.impossible (h : Frame P Q L B δ J) : False := by
  obtain ⟨M,he,hn,hm,hd⟩ := h.mother.factorization
  obtain ⟨Z,hz⟩ := h.point he hn
  obtain ⟨θ,y,p,q,hs,ha⟩ := hz.angle
  obtain ⟨T,c,ht,hc,hT⟩ := h.mother.compressed he hm hd
  obtain ⟨hu,hv⟩ := normalize h.mother.bn hn hc hT
  have e := equations ((unit_degree B M).trans_eq hd) ((unit_degree B T).trans ht)
    (unit_zero hn) (unit_zero hu) hv
  exact Certificate.impossible e (Certificate.angle ha (speed_zero h.mother.bn hn hs))

theorem sixteenth (h : Branch P Q H z 84 2 3 60 24 3 1 12 2 20) : False := by
  obtain ⟨U,V,W,a,j,ha,g⟩ := input h
  obtain ⟨P,Q,L,B,δ,J,r⟩ := frame g ha
  exact r.impossible

end J2.TwoFiftyTwo.Twenty
