module

public import J2.MomentOrder.Chart
public import J2.Residue.ReadZoom
public import J2.UnitGap.Input

/-! # Transporting square-quotient moments across one or two integral slopes -/

@[expose] public section
noncomputable section
namespace J2.SevenGap
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] {P Q : Plane K} {t v : K}
    {d i j l N : ℕ}

/-- The two parent multiplicities are twelve and three.  The gap
from the parent slope to slope three is one or two. -/
structure Parent (d : ℕ) (P Q : Plane K) (t : K) : Prop where
  gap : d = 1 ∨ d = 2
  sep : t ≠ 0
  source : Source Q P (75*d) (45*d) (d+2)
  roots : ∃ a : K, a ≠ 0 ∧ border Q = C a*((X-C 0)^60*(X-C t)^15)
  first : Level (dir 1 (↑(d+4:ℕ))) P 45
  second : Level (dir 1 (↑(d+4:ℕ))) Q 75
  left : Bound (inward d 1) P (-((d:ℤ)*36))
  right : Bound (inward d 1) Q (-((d:ℤ)*60))

abbrev innerP (d : ℕ) (P : Plane K) := Cluster.focus d 1 36 P
abbrev innerQ (d : ℕ) (Q : Plane K) := Cluster.focus d 1 60 Q

theorem Parent.degree (h : Parent d P Q t) : (border Q).natDegree = 75 := by
  obtain ⟨a,ha,hb⟩ := h.roots
  rw [hb,natDegree_C_mul ha,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_pow,natDegree_pow,natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem Parent.zoom (h : Parent d P Q t) (j : ℕ) :
    Residue.zoom d 1 (y K^j*P^2) = x K^(d*(j+72))*(y K^j*innerP d P^2) := by
  have hx : Residue.zoom d 1 P = x K^(d*36)*innerP d P := by
    have hb : Bound (inward d 1) P (-(↑(d*36:ℕ):ℤ)) := by
      rw [Nat.cast_mul]; exact h.left
    exact zoom_eq hb
  have hy : Residue.zoom d 1 (y K) = x K^d*y K := by simp [Residue.zoom]
  rw [map_mul,map_pow,map_pow,hx,hy,mul_pow,mul_pow,← pow_mul,← pow_mul,
    mul_mul_mul_comm,← pow_add,show d*j+d*36*2 = d*(j+72) by ring]

variable [CharZero K] [IsAlgClosed K]

theorem Parent.only (h : Parent d P Q t) (hi : i < 20*d)
    (hv : AtIndex Q (y K^j*P^2) 75 640 i v) : Value Q (y K^j*P^2) 60 640 i v := by
  obtain ⟨a,ha,hb⟩ := h.roots
  have hd := h.gap
  have hj : PowerSource Q (y K^j*P^2) (75*d) (90*d) (d+2) :=
    ⟨P,45*d,2,dvd_mul_left _ _,by ring,h.source⟩
  have hh := AtIndex.only (k := 60) (l := 15) hv (by decide) (by decide)
    (by omega) ha (Ne.symm h.sep) hb hj (by rcases hd with rfl|rfl <;> decide) (by omega)
  simpa only [center,map_zero,add_zero,subst_id] using hh

theorem Parent.lift (h : Parent d P Q t) (hj : j ≤ 2) (hn : N ≤ 300)
    (hi : i < 20*d) (he : l+d*(j+13) = i)
    (hv : AtIndex Q (y K^j*P^2) 75 640 i v) :
    AtIndex (innerQ d Q) (y K^j*innerP d P^2) 60 N l v := by
  have hd := h.gap
  refine (h.only hi hv).zoom_to (b := 1) (by decide) (by omega) (by decide) h.right (h.zoom j) ?_ ?_
  · rcases hd with rfl|rfl <;> omega
  rcases hd with rfl|rfl <;> omega

theorem Parent.early (h : Parent d P Q t) (hj : j ≤ 2) (hn : N ≤ 300)
    (hi : i ≤ d*(j+16)) (hv : AtIndex Q (y K^j*P^2) 75 640 i v)
    (h₀ : ∀ p ≤ 3*d, AtIndex (innerQ d Q) (y K^j*innerP d P^2) 60 N p v → v = 0) : v = 0 := by
  have hd := h.gap
  have hi' : i < 20*d := by rcases hd with rfl|rfl <;> omega
  by_contra hne
  have hl := (h.only hi' hv).zoom_min (b := 1) hne (by decide) (by omega) (by decide)
    h.right ⟨_,h.zoom j⟩ (by rcases hd with rfl|rfl <;> omega)
  exact hne (h₀ (i-d*(j+13)) (by rcases hd with rfl|rfl <;> omega)
    (h.lift hj hn hi' (by rcases hd with rfl|rfl <;> omega) hv))

theorem Parent.transfer (h : Parent d P Q t) (hj : j ≤ 2) (hn : N ≤ 300)
    (hl : l = 3*d+1)
    (h₀ : ∀ q < j, ∀ p ≤ 3*d, ∀ v,
      AtIndex (innerQ d Q) (y K^q*innerP d P^2) 60 N p v → v = 0) :
    AtIndex (innerQ d Q) (y K^j*innerP d P^2) 60 N l 0 := by
  have hd := h.gap
  refine h.lift hj hn (i := l+d*(j+13)) (by rcases hd with rfl|rfl <;> omega) rfl ?_
  have ht : AtIndex Q (vertical (X^j)*P^2) 75 640 (l+d*(j+13)) 0 := by
    refine MomentOrder.power_top h.source (by omega) h.second h.first h.degree
      (by decide) (by omega) (E' := 300) (F' := 180) (by omega) (by omega) (by omega)
      (natDegree_X_pow _) (monic_X_pow _) (by rcases hd with rfl|rfl <;> omega) ?_
    intro q hq i hi
    refine ⟨X^q,monic_X_pow _,natDegree_X_pow _,fun v hv => ?_⟩
    rw [map_pow,vertical_X] at hv
    exact h.early (by omega) hn (by rcases hd with rfl|rfl <;> omega) hv
      (fun p hp => h₀ q hq p hp v)
  rwa [map_pow,vertical_X] at ht

end J2.SevenGap
