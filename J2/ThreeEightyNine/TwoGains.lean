module

public import J2.ThreeEightyNine.TwoBalance

/-! # Multiplicative bounds for products of tests -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

/-- Simultaneous orders at the central point, the marked chart and
the possible side charts. -/
structure Gains (A b : K) (a : K → Arc K) (G : Plane K) (i j k : ℕ) : Prop where
  mid : Van i (Eights.mid b G)
  main : ∀ z, z^2 = A → Van j ((a z).view z G)
  side : ∀ z, z^2 = A → (a z).w = 0 → Van k ((a z).side z G)

def Active (A : K) (a : K → Arc K) := ∀ z, z^2 = A → (a z).w ≠ 0

namespace Gains

variable {i' j' k' d l : ℕ} {D U V : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem mul (h : Gains A b a G i j k) (g : Gains A b a H i' j' k') :
    Gains A b a (G*H) (i+i') (j+j') (k+k') := by
  constructor
  · rw [map_mul]; exact h.mid.mul g.mid
  · intro z hz; rw [map_mul]; exact (h.main z hz).mul (g.main z hz)
  intro z hz he; rw [map_mul]; exact (h.side z hz he).mul (g.side z hz he)

omit [CharZero K] [IsAlgClosed K] in
theorem pow (h : Gains A b a G i j k) (r : ℕ) : Gains A b a (G^r) (i*r) (j*r) (k*r) := by
  constructor
  · rw [map_pow]; exact h.mid.pow _
  · intro z hz; rw [map_pow]; exact (h.main z hz).pow _
  intro z hz he; rw [map_pow]; exact (h.side z hz he).pow _

omit [CharZero K] [IsAlgClosed K] in
theorem line (A b : K) (a : K → Arc K) : Gains A b a (line2 b) 3 0 0 := by
  refine ⟨?_,fun _ _ => Van.nil _,fun _ _ _ => Van.nil _⟩
  rw [mid_line]
  exact (Van.pure _).right _

theorem vanish (h : Gains A b a G i j k) (g : Twin P Q R T f J A 4)
    (hc : Charts P Q A b a) (ht : Tested P Q 2 G l v)
    (hb : l ≤ 750 ∧ l+1 ≤ i+723 ∧ 2*l+1 ≤ j+1446)
    (he : Active A a ∨ (2*l+1 ≤ j+1445 ∧ 2*l+1 ≤ k+1449)) : v = 0 := by
  apply g.vanish hc ht hb.1 (h.mid.low (by omega))
  intro z hz
  refine ⟨(h.main z hz).low (by omega),fun hw => ?_⟩
  have := he.resolve_left (fun ha => ha z hz hw)
  exact ⟨(h.main z hz).low (by omega),(h.side z hz hw).low (by omega)⟩

theorem read (h : Gains A b a G i j k) (g : Twin P Q R T f J A 4)
    (hc : Charts P Q A b a) (hf : Mother f F L W c)
    (ht : Jet K d G D U V) (hu : F ∣ U)
    (hb : 719+d ≤ 750 ∧ 719+d+1 ≤ i+723 ∧ 2*(719+d)+1 ≤ j+1446)
    (he : Active A a ∨ (2*(719+d)+1 ≤ j+1445 ∧ 2*(719+d)+1 ≤ k+1449)) :
    row T 4 D = 0 :=
  h.vanish g hc (ht.first g rfl (g.row_base hf hu)) hb he

end Gains

theorem Twin.gains (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hf : Mother f F L W c) (m : Forms A b F) :
    Gains A b a m.q 3 3 3 ∧ ∀ p, Gains A b a (m.H₂ p) 0 3 3 := by
  refine ⟨⟨m.mid_q,fun z hz => (m.third_q _ hz (g.calibrate h hf m hz)).order,
    fun z hz _ => m.side_q _ hz (g.calibrate h hf m hz)⟩,fun p => ?_⟩
  exact ⟨Van.nil _,fun z hz => (m.third_H _ hz p (g.calibrate h hf m hz)).order,
    fun z hz _ => m.side_H _ hz p (g.calibrate h hf m hz)⟩

end J2.ThreeEightyNine.Eights
