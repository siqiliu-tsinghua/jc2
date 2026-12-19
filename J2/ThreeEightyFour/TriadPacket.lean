module

public import J2.ThreeEightyFour.TriadLayers

/-! # Six-row reduction of the small output -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

/-- At height n the expression is scaled by Dⁿ. Each step adds four
possible columns, with a linear interpolation in the odd column. -/
inductive Packet (K : Type*) [Field K] : ℕ → Type _
  | start (c : K) : Packet K 0
  | step {n : ℕ} (prev : Packet K n) (c e r : K) (l : K[X]) (lin : l.natDegree ≤ 1) :
      Packet K (n+1)

namespace Packet
def render (D W H : Plane K) : {n : ℕ} → Packet K n → Plane K
  | _, start c => MvPolynomial.C c
  | _, @step _ _ n prev c e r l _ =>
    D * prev.render D W H + MvPolynomial.C c*H^(2*n+2) +
      MvPolynomial.C e*D*W*H^(2*n+1) + along l*H^(2*n+1) +
      MvPolynomial.C r*D^2*W^2*H^(2*n)

def expand (b u : K) (f g : K[X]) (t : Packet K n) :=
  t.render (along (base b)) (W b f) (cubic b u f g)
end Packet

variable {p q : Place K}
section
omit [IsAlgClosed K]

theorem Frame.start (h : Frame b f p q P 0) (e : Chart b u f g p q) :
    ∃ c : K, P = along (base b)^8*MvPolynomial.C c := by
  obtain ⟨A,ha,hq⟩ := quotient (h.divides e (i := 8) (by decide)) (m := 0)
    (h.inf.degree h.hy (by decide))
  rw [eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)] at hq
  obtain ⟨G,rfl⟩ := h.hy.of_along
  simp only [slice_along,↓reduceIte] at hq
  exact ⟨_,by rw [hq,map_mul,map_pow,along_C]⟩

theorem Frame.reduce (h : Frame b f p q P (6*(n+1))) (e : Chart b u f g p q)
    (hn : n+1 ≤ 8) :
    ∃ (c a r : K) (A : K[X]), A.natDegree ≤ 1 ∧
      Frame b f p q (P-layer b u f g (C c) (7-n) 0 (2*n+2)
        -layer b u f g (C a) (8-n) 1 (2*n+1)
        -layer b u f g A (7-n) 0 (2*n+1)
        -layer b u f g (C r) (9-n) 2 (2*n)) (6*n) := by
  rw [Nat.mul_add,Nat.mul_one] at h
  obtain ⟨c,h₁⟩ := h.scalar e (7-n) 0 (2*n+2) (by omega) (by omega) (by omega) (by omega)
  have h₂ := h₁.gap e (by omega)
  obtain ⟨a,h₃⟩ := h₂.scalar e (8-n) 1 (2*n+1) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨A,ha,h₄⟩ := h₃.peel e (7-n) 0 (2*n+1) 1 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨r,h₅⟩ := h₄.scalar e (9-n) 2 (2*n) (by omega) (by omega) (by omega) (by omega)
  exact ⟨c,a,r,A,ha,h₅.gap e (by omega)⟩

theorem Frame.decompose (e : Chart b u f g p q) (hn : n ≤ 8)
    (h : Frame b f p q P (6*n)) :
    ∃ t : Packet K n, P = along (base b)^(8-n)*t.expand b u f g := by
  induction n generalizing P with
  | zero =>
    obtain ⟨c,hc⟩ := h.start e
    exact ⟨.start c,hc⟩
  | succ n ih =>
    obtain ⟨c,a,r,A,ha,h₁⟩ := h.reduce e hn
    obtain ⟨t,ht⟩ := ih (by omega) h₁
    refine ⟨.step t c a r A ha,?_⟩
    simp only [layer,along_C,pow_zero,pow_one,mul_one,Packet.expand,Packet.render,
      show 8-(n+1) = 7-n by omega,show 8-n = 7-n+1 by omega,
      show 9-n = 7-n+2 by omega,pow_add] at ht ⊢
    linear_combination ht

omit [CharZero K] in
theorem Corner.scaled {d : K} (h : Corner P p) (e : Root b p.a d) :
    ∃ (A : K[X]) (v : K),
      p.Trace (along (base b)^8*P) 45 A (C v * derivative A) := by
  obtain ⟨A,v,_,ha⟩ := h.trace
  refine ⟨C d^8*A,v,?_⟩
  have hs : p.Trace (along (base b)^8*P) 45 _ _ := ((Place.trace_D e).pow 8).mul ha
  simpa [derivative_mul,derivative_pow,mul_assoc,mul_left_comm,mul_comm] using hs

end

theorem Rows.packet (h : Rows P b c f) (hp : Pair P Q b)
    (e : Chart b u f g p q) (hl : Corner P p) (hr : Corner P q) :
    ∃ t : Packet K 8, along (base b)^8*P = t.expand b u f g := by
  obtain ⟨_,_,h₁⟩ := hl.scaled e.left.root
  obtain ⟨_,_,h₂⟩ := hr.scaled e.right.root
  have hd := Infinity.basic (correction b f) (along_degree (base_degree b).le (-2))
  have hi : Infinity (correction b f) P 0 := ⟨144,hp.rp,h.width hp⟩
  have hh : Frame b f p q (along (base b)^8*P) (6*8) :=
    ⟨((along_bound _).pow 8).mul hp.hp,(hd.pow 8).mul hi,⟨_,_,h₁⟩,⟨_,_,h₂⟩⟩
  simpa using hh.decompose e (by decide)

end J2.ThreeEightyFour.Triad
