module

public import J2.FourClusters.Motion

/-! # A product rule for the two projected variations -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


def active (i : ℕ) := 0 < i ∧ (i ≤ 5 ∨ i = 8)

def deviation (P : Plane K) (a b c d : K) (i : ℕ) :=
  if i = 4 then fourth P a b else
  if i = 8 then eighth P a b c d else coeffX P i

/-- A partial solution of the order-one through order-eight identities.
Six and seven are unrestricted. -/
def Through (P : Plane K) (a b c d : K) (n : ℕ) :=
  ∀ i, active i → i < n → deviation P a b c d i = 0

theorem Through.quiet (h : Through P a b c d i) (hn : n ≤ i) (hl : n ≤ 6) : Quiet P n := by
  intro j hj ht he
  simpa only [deviation,ite_eq_right he,ite_eq_right (by omega : j ≠ 8)] using
    h j ⟨hj,.inl (by omega)⟩ (by omega)

theorem Through.four (h : Through P a b c d 8) : coeffX P 4 = act a b (border P) := by
  exact sub_eq_zero.mp (show fourth P a b = 0 from h 4 ⟨by decide,.inl (by decide)⟩ (by decide))

theorem Through.motion (h : Through P a b c d 9) : Motion P a b c d :=
  ⟨h.quiet (by decide) le_rfl,h 4 ⟨by decide,.inl (by decide)⟩ (by decide),
    h 8 ⟨by decide,.inr rfl⟩ (by decide)⟩

theorem Motion.deviation_eq (h : Motion P a b c d) (hi : active i) :
    deviation P a b c d i = 0 := by
  unfold deviation
  split
  · exact h.first
  split
  · exact h.second
  unfold active at hi
  exact h.quiet i hi.1 (by omega) (by assumption)

theorem Motion.through (h : Motion P a b c d) (n : ℕ) : Through P a b c d n :=
  fun _ hi _ => h.deviation_eq hi

theorem act_mul (a b c : K) (f g : K[X]) :
    act (a+c) b (f*g) = act a b f*g+f*act c b g := by
  rw [act,act,act,map_add,GD.radial,GD.radial,GD.radial,derivative_mul]
  ring

theorem act_add (a b : K) (f g : K[X]) : act a b (f+g) = act a b f+act a b g := by
  simp only [act,GD.radial,map_add]
  ring

theorem deviation_add (P Q : Plane K) (a b c d : K) (i : ℕ) :
    deviation (P+Q) a b c d i = deviation P a b c d i + deviation Q a b c d i := by
  simp only [deviation,fourth,eighth,coeffX_add,map_add,act_add]
  split
  · ring
  split <;> ring

theorem deviation_congr (he : x K^9 ∣ P-Q) (hi : active i) (a b c d : K) :
    deviation P a b c d i = deviation Q a b c d i := by
  have h₀ := coeffX_eq he (by decide : 0 < 9)
  rw [coeffX_zero,coeffX_zero] at h₀
  unfold active at hi
  rw [deviation,deviation,fourth,fourth,eighth,eighth,h₀,
    coeffX_eq he (by decide : 4 < 9),coeffX_eq he (by decide : 8 < 9),coeffX_eq he (by omega : i < 9)]

theorem deviation_mul (hp : Through P a b c d i) (hq : Through Q r b s d i) (hi : active i) :
    deviation (P*Q) (a+r) b (c+s) d i =
      deviation P a b c d i*border Q+border P*deviation Q r b s d i := by
  have hl : 0 < i := hi.1
  rcases hi.2 with he | rfl
  · have hu := (hp.quiet le_rfl (by omega)).project (hq.quiet le_rfl (by omega)) hl he
    unfold deviation
    split
    · subst i
      rw [fourth,fourth,fourth,hu,map_mul,act_mul]
      ring
    rw [ite_eq_right (by omega : i ≠ 8),ite_eq_right (by omega : i ≠ 8),
      ite_eq_right (by omega : i ≠ 8),hu,add_comm]
  have h₈ := (hp.quiet (by decide : 6 ≤ 8) le_rfl).eight (hq.quiet (by decide) le_rfl)
  have h₄ := (hp.quiet (by decide : 4 ≤ 8) (by decide)).project
    (hq.quiet (by decide) (by decide)) (by decide) (by decide)
  change eighth _ _ _ _ _ = eighth _ _ _ _ _ * _+_*eighth _ _ _ _ _
  rw [eighth,eighth,eighth,h₈,h₄,map_mul,act_add,act_mul,act_mul,act_mul,hp.four,hq.four]
  ring

theorem Motion.mul (hp : Motion P a b c d) (hq : Motion Q r b s d) :
    Motion (P*Q) (a+r) b (c+s) d := by
  apply Through.motion
  intro i hi _
  rw [deviation_mul (hp.through i) (hq.through i) hi,hp.deviation_eq hi,hq.deviation_eq hi]
  ring

end J2.FourClusters
