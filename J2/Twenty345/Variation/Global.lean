module

public import J2.Twenty345.Variation.Speed
public import J2.Twenty345.Link

/-! # The first variation in every moment of the principal table -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors
open Hankel
variable {α k : K → K} {w : K}

/-- The infinitesimal operator at the fifth-power clock. -/
def act (B p : K[X]) := 2*derivative B*p+3*B*derivative p

omit [IsAlgClosed K] in
theorem Local.formula (g : Local P Q z w u c)
    (h : Input P Q R f J) (hz : f.rootMultiplicity z = 3)
    (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B))
    {j : ℕ} (hv : Value (center z P) (center z (y K^j*Q)) 6 128 7 v) :
    v = (act B (X^j)).eval z*w/5 := by
  obtain ⟨hu,hc⟩ := g.speed h hz hp
  simp only [act,eval_add,eval_mul,eval_pow,eval_ofNat,eval_X]
  linear_combination g.next j v hv/3 + 2*z^j*w/15*hc + (derivative (X^j)).eval z*w/5*hu

variable (h : Input P Q R f J) (b₀ : Spots P Q f J α k) (ht : Moments P Q T)
include h b₀ ht

omit [CharZero K] in
theorem identify (hz : z ∈ group f 3) (g : Local P Q z w u c) :
    w = first f k z := by
  have hr : AtIndex P Q (2*20) 128 6 (entry (T 0) 6 39) :=
    ⟨P,T 0,by simpa only [pow_zero,one_mul] using ((ht 0).forward 128),rfl⟩
  obtain ⟨a,_,he⟩ := hr.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hh := (mem_group (by decide : 0 < 3)).mp hz
  specialize he z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hh] at he
  rw [← g.base _ he]
  simpa using (b₀ z hz).base (G := 1) (by simpa using he : Value (center z P)
    (center z (1*Q)) 6 128 6 (a z))

theorem seventh (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B)) (j : ℕ) :
    5*(forward T 40 j).coeff 7 = ∑ z ∈ group f 3, (act B (X^j)).eval z*first f k z := by
  have hr : Read P (y K^j*Q) P 40 128 (forward T 40 j) := ⟨_,(ht j).forward _,rfl⟩
  have hh : (forward T 40 j).coeff 7 =
      ∑ z ∈ group f 3, (act B (X^j)).eval z*first f k z/5 := by
    apply h.read hr (by decide)
    intro z hz v hv
    have hz' := (mem_group (by decide : 0 < 3)).mp hz
    obtain ⟨w,u,c,g⟩ := point h hz'
    rw [← identify h b₀ ht hz g]
    exact g.formula h hz' hp hv
  rw [hh,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem silent (hp : 5*coeffX P 1 = 2*f*(5*f*derivative B-3*derivative f*B))
    (j : ℕ) (hj : j ≤ 3) :
    ∑ z ∈ group f 3, (act B (X^j)).eval z*first f k z = 0 := by
  rw [← seventh h b₀ ht hp j,mul_eq_zero]
  exact .inr (by by_contra e;have := (h.third_degree ht j hj 7 e).2;contradiction)

end J2.Twenty345.Variation
