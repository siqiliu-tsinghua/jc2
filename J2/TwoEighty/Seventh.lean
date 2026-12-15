module

public import J2.ElevenAdic.Extra
public import J2.ElevenThird.Positive

/-! # The elevenfold terminal of the 3 to 5 track -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open IsLocalRing

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}

theorem seventh [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 56 3 5 44 12 4 1 4 3 11) : False := by
  obtain ⟨P,Q,R,f,J,g⟩ := ElevenFive.input h
  obtain ⟨A,B,κ,ha,hs⟩ := ElevenThird.solution g
  obtain ⟨O,hp⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  obtain ⟨s,hc⟩ := ElevenThird.setup O ha hs
  obtain ⟨hn,hz,t,ht,hf,hu,hd⟩ := ElevenAdic.extra s
  have he := ElevenThird.reduce s hc
  exact ElevenThird.positive (s.system.map (residue O)) he
    (by rwa [Polynomial.coeff_map]) hz ht hf
    (by rwa [Polynomial.coeff_map,Polynomial.coeff_map]) (by rwa [Polynomial.coeff_map])

end J2.TwoEighty
