module

public import J2.ThreeEightyNine.TwoExpand

/-! # Comparing the square at order 726 on both exterior branches -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

namespace Forms

variable (m : Forms A b F)

omit [CharZero K] [IsAlgClosed K]

theorem sixth_square (w : Arc K) (hz : z^2 = A) (he : m.drift w = 0) (t : K) :
    Term 6 w.gap (w.view z (m.square t)) ((z*(2*z*w.w))^2-t*z) := by
  have h := m.third_q w hz he
  have hh : Term 6 w.gap ((w.view z m.q)^2) ((z*(2*z*w.w))^2) := by
    by_cases hw : w.w = 0
    · rw [show w.gap = 2 by simp [Arc.gap,hw],hw,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
      exact Van.start ((h.zero (by rw [hw,mul_zero,mul_zero])).pow 2)
    rw [show w.gap = 1 by simp [Arc.gap,hw]]
    exact h.sq
  rw [square,map_sub,map_pow,map_mul,map_mul,map_pow,Arc.view_C,Arc.view_x,← pow_mul]
  exact hh.sub ((Term.pure t 6 w.gap).mul ((w.line z b).low w.two))

theorem sixth (w : Arc K) (hz : z^2 = A) (he : m.drift w = 0) (t : K) :
    Term 6 w.gap (w.view z (line2 b*m.square t)) (z*((z*(2*z*w.w))^2-t*z)) := by
  rw [map_mul]
  exact ((w.line z b).low w.two).mul (m.sixth_square w hz he t)

theorem side_square (w : Arc K) (hz : z^2 = A) (he : m.drift w = 0) (t : K) :
    Van 6 (w.side z (m.square t)) := by
  rw [square,map_sub,map_pow,map_mul,map_mul,map_pow,Arc.side_x,← pow_mul]
  exact ((m.side_q w hz he).pow 2).sub (((Van.pure 6).left _).right _)

end Forms

namespace Twin

theorem row_base (g : Twin P Q R T f J A n) (hf : Mother f F L W c)
    {D : K[X]} (hd : F ∣ D) : row T 3 D = 0 := by
  obtain ⟨U,rfl⟩ := hd
  simpa using g.toThree.full_denominator hf (r:=0) (by decide) U

theorem read_square (g : Twin P Q R T f J A 4) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b))) :
    Tested P Q 2 (line2 b*m.square t) 726 0 := by
  have hh := ((Jet.line b).mul (m.test_square t)).probe g (l:=726) (i:=4)
    (by decide) (by decide)
  rw [g.early (4-2) (by decide),add_zero,zero_mul,add_zero,mul_comm (X-C b) (F^2),
    show (X-C b)*(2*F*(-C A*(X-C b))-C t*(X-C b)) =
      F*(2*(-C A)*(X-C b)^2)-C t*(X-C b)^2 by ring,
    map_sub,g.row_base hf (dvd_mul_right _ _),← smul_eq_C_mul,map_smul,smul_eq_mul,
    g.line_moment,ht,zero_sub,add_neg_cancel] at hh
  exact hh

theorem balance (g : Twin P Q R T f J A 4) (h : Charts P Q A b a) (hf : Mother f F L W c)
    (m : Forms A b F) (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b))) (hz : z^2 = A) :
    (z*(2*z*(a z).w))^2 = t*z := by
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  have hh := g.read_square hf m ht
  have hh' := ((Jet.line b).mul ((Jet.line b).mul (m.test_square t))).beside g
    (l:=726) (by decide) (by decide)
  have he := g.compare_term h hz (r:=3) (by decide) hh hh' (u:=z*((z*(2*z*(a z).w))^2-t*z))
    ?_ ?_ ?_ (m.sixth _ hz (g.calibrate h hf m hz) t)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  · rw [map_mul]
    exact ((m.mid_square t).left _).low (by decide)
  · intro s hs
    exact (m.sixth _ hs (g.calibrate h hf m hs) t).order
  intro s hs _
  rw [map_mul]
  exact ((m.side_square _ hs (g.calibrate h hf m hs) t).left _).low (by decide)

end Twin

end J2.ThreeEightyNine.Eights
