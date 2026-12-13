module

public import J2.Path.Routes

/-! # A chain of actual intermediate sides is covered by the finite route list -/

@[expose] public section
noncomputable section
namespace J2
open Sieve Opposite

variable {K : Type*} [Field K] {P Q : Plane K} {r s g : ℕ}
  {w x y : Vertex} {a b n : ℕ} {m t : List ℕ} {l : List (Vertex × List ℕ)}

inductive Transition (P Q : Plane K) (r s g : ℕ) : Vertex → Vertex → List ℕ → Prop
  | step {p q i j d M B u v len D c : ℕ} {H : Plane K} {L κ : Polynomial K}
      (side : PositiveSide P Q H r s g M B p q u v len D c)
      (old : Inherited P r i j d) (pos : 0 < d) (angle : v*i < u*j)
      (positions : GD.Positions c D u ((M-B)/D) p (row H) L κ) :
      Transition P Q r s g ⟨p,q,i,j,d⟩ ⟨M,B,u,v,d.lcm (denominator D c)⟩ (masses L)

inductive RouteProof (P Q : Plane K) (r s g : ℕ) :
    Vertex → Vertex → List (Vertex × List ℕ) → Prop
  | refl (w : Vertex) : RouteProof P Q r s g w w []
  | cons {w x y : Vertex} {m l} (side : Transition P Q r s g w x m)
      (tail : RouteProof P Q r s g x y l) : RouteProof P Q r s g w y ((x,m)::l)

theorem Transition.bounds (h : Transition P Q r s g w x m) :
    w.M < x.M ∧ w.B < x.B ∧ w.step ∣ x.step := by
  cases h with
  | step side => exact ⟨side.left,side.low,Nat.dvd_lcm_left _ _⟩

theorem RouteProof.bounds (h : RouteProof P Q r s g w x l) :
    w.M ≤ x.M ∧ w.B ≤ x.B ∧ w.step ∣ x.step := by
  induction h with
  | refl => exact ⟨le_rfl,le_rfl,dvd_refl _⟩
  | cons side _ ih =>
    obtain ⟨h₁,h₂,h₃⟩ := side.bounds
    exact ⟨h₁.le.trans ih.1,h₂.le.trans ih.2.1,h₃.trans ih.2.2⟩

theorem RouteProof.snoc (h : RouteProof P Q r s g w x l) (e : Transition P Q r s g x y t) :
    RouteProof P Q r s g w y (l ++ [(y,t)]) := by
  induction h with
  | refl => exact .cons e (.refl _)
  | cons side _ ih => exact .cons side (ih e)

variable [CharZero K] [IsAlgClosed K]

theorem Transition.cover (h : Transition P Q r s g w x m) (ha : x.M ≤ a) (hb : x.B ≤ b)
    (hd : w.step ∣ b) {z : Route} (hz : z ∈ routes r s a b n x) :
    z.prepend x m ∈ routes r s a b (n+1) w := by
  obtain ⟨hl,hq,_⟩ := h.bounds
  rw [routes,ite_eq_right (not_not.mpr hd),ite_eq_right (hq.trans_le hb).ne]
  cases h with
  | @step p q i j d M B u v len D c H L κ side old pos angle ho =>
    obtain ⟨ht,hh⟩ := side.side_mem ho old angle
    obtain ⟨hdv,_⟩ := side.positions
    obtain ⟨hg,h₁,h₂⟩ := side.primitive_pair
    obtain ⟨t,he⟩ := ht
    have h₀ : 0 < t := Nat.pos_of_mul_pos_left (he ▸ side.pos : 0 < d*t)
    have hx : M = p+d*(u*t) := by rw [side.width,he,mul_left_comm u d]
    have hy : B = q+d*(v*t) := by rw [side.rise,he,mul_left_comm v d]
    have h₃ : (v*t) ≤ (b-q)/d := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [mul_comm]; change B ≤ b at hb; omega)
    have h₄ : (u*t) ≤ (a-p)/d := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [mul_comm]; change M ≤ a at ha; omega)
    refine mem_over h₃ ?_
    rw [ite_eq_right (Nat.mul_pos side.vp' h₀).ne']
    refine mem_over h₄ ?_
    have hw : u*B-v*M = D := by
      have := side.weight
      rw [← Nat.cast_mul,← Nat.cast_mul] at this
      omega
    simp only [← hx,← hy,extendAt,hg,h₁,h₂,hw,← side.source]
    rw [ite_eq_left ⟨side.left,side.low,angle,side.slope,side.lower,hdv,⟨t,he⟩⟩]
    exact List.mem_flatMap.mpr ⟨_,hh,List.mem_map.mpr ⟨z,hz,rfl⟩⟩

theorem RouteProof.cover (h : RouteProof P Q r s g w x l)
    (ha : x.M ≤ a) (hd : x.step ∣ x.B) (hn : x.B-w.B ≤ n) :
    (⟨x.M,x.step,l⟩ : Route) ∈ routes r s a x.B n w := by
  induction h generalizing n with
  | refl =>
    cases n <;> simp [routes,hd]
  | cons side tail ih =>
    obtain ⟨_,hl,hdv⟩ := side.bounds
    obtain ⟨h₁,h₂,h₃⟩ := tail.bounds
    cases n with
    | zero => omega
    | succ n =>
      exact side.cover (h₁.trans ha) h₂ ((hdv.trans h₃).trans hd) (ih ha hd (by omega))

end J2
