module

public import J2.TwoForty.Triple.Power

/-! # An odd cubic through the three moving centers -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q G : Plane K} {a r c d e l z α β J u : K}
    {f : Polynomial K}

/-- The trial cubic is odd under simultaneous reflection of both coordinates. -/
def cubic (a c d e l : K) :=
  y K^3+C (-(a^2))*y K+C c*(x K*y K^2)+C d*x K+C e*(x K^2*y K)+C l*x K^3

theorem cubic_bound (a c d e l : K) : Bound ordinary (cubic a c d e l) 3 := by
  have hx : Bound ordinary (x K) 1 := bound_x _ _
  have hy : Bound ordinary (y K) 1 := bound_y _ _
  apply Bound.add
  · apply Bound.add
    · apply Bound.add
      · apply Bound.add
        · exact ((hy.pow 3).mono (by decide)).add ((hy.C_mul _).mono (by decide))
        exact ((hx.mul (hy.pow 2)).C_mul _).mono (by decide)
      exact (hx.C_mul _).mono (by decide)
    exact (((hx.pow 2).mul hy).C_mul _).mono (by decide)
  exact ((hx.pow 3).C_mul _).mono (by decide)

theorem cubic_odd (a c d e l : K) : Congruent (cubic a c d e l) 2 3 := by
  have h {U V : Plane K} (hu : Congruent U 2 3) (hv : Congruent V 2 3) :
      Congruent (U+V) 2 3 :=
    fun m hm => (Finset.mem_union.mp (support_add hm)).elim (hu m) (hv m)
  have hl {U : Plane K} (hu : Congruent U 2 1) : Congruent U 2 3 :=
    fun m hm => (hu m hm).trans (by decide)
  have hx : Congruent (x K) 2 1 := congruent_X _ _ _
  have hy : Congruent (y K) 2 1 := congruent_X _ _ _
  apply h
  · apply h
    · apply h
      · exact h (h (hy.pow 3) ((congruent_C _ _).mul (hl hy)))
          ((congruent_C _ _).mul (hx.mul (hy.pow 2)))
      exact (congruent_C _ _).mul (hl hx)
    exact (congruent_C _ _).mul ((hx.pow 2).mul hy)
  exact (congruent_C _ _).mul (hx.pow 3)

theorem cubic_border (a c d e l : K) : border (cubic a c d e l) = base a := by
  simp [cubic,base]
  ring

/-- A cubic matches the center of the triple through its cubic coefficient. -/
structure Fits (G : Plane K) (z α β : K) : Prop where
  low : x K ∣ zoom 1 1 G
  lead : ∃ t : K, t ≠ 0 ∧ ∃ L : Plane K,
    view z α β G = x K^7*L ∧ border L = Polynomial.C t*Polynomial.X

theorem at_root (h : r^3-a^2*r = 0) (c d e l : K) :
    x K ∣ zoom 1 1 (center r (cubic a c d e l)) := by
  have h₀ := congrArg (C (σ := Fin 2)) h
  simp only [map_sub,map_mul,map_pow,map_zero] at h₀
  refine ⟨C (3*r^2-a^2)*y K + C (3*r)*x K*y K^2+x K^2*y K^3+
    C c*(x K*y K+C r)^2+C d+C e*x K*(x K*y K+C r)+C l*x K^2,?_⟩
  simp [zoom,center,cubic,map_ofNat]
  linear_combination h₀

@[simp] theorem view_C (z α β t : K) : view z α β (C t) = C t := by
  simp [view,zoom,center,Residue.slide]

set_option maxHeartbeats 800000 in
theorem expansion (hr : r^3-a^2*r = 0)
    (h₁ : (3*r^2-a^2)*z+c*r^2+d = 0)
    (h₂ : (3*r^2-a^2)*α+r*(3*z^2+2*c*z+e) = 0)
    (β l : K) :
    let t := (3*r^2-a^2)*β+2*r*(3*z+c)*α+z^3+c*z^2+e*z+l
    ∃ H, view z α β (center r (cubic a c d e l)) =
      x K^6*C t+x K^7*(C (3*r^2-a^2)*y K+x K*H) := by
  let T := C β+x K*y K
  let U := C α+x K^2*T
  let S := C z+x K^2*U
  refine ⟨C r*(2*(3*C z+C c)*T+3*U^2)+U*(S^2+S*C z+C z^2+C c*(S+C z)+C e),?_⟩
  have h₀ := congrArg (C (σ := Fin 2)) hr
  have h₃ := congrArg (C (σ := Fin 2)) h₁
  have h₄ := congrArg (C (σ := Fin 2)) h₂
  simp only [map_sub,map_mul,map_pow,map_add,map_zero,map_ofNat] at h₀ h₃ h₄
  dsimp only [S,U,T]
  simp only [center,cubic,map_mul,map_pow,map_add,subst_C,subst_x,subst_y,view_x,view_y,
    view_C,map_neg,map_sub,map_ofNat]
  linear_combination h₀+x K^2*h₃+x K^4*h₄

theorem fitted (hr : r^3-a^2*r = 0) (hn : 3*r^2-a^2 ≠ 0)
    (h₁ : (3*r^2-a^2)*z+c*r^2+d = 0)
    (h₂ : (3*r^2-a^2)*α+r*(3*z^2+2*c*z+e) = 0)
    (h₃ : (3*r^2-a^2)*β+2*r*(3*z+c)*α+z^3+c*z^2+e*z+l = 0) :
    Fits (center r (cubic a c d e l)) z α β := by
  obtain ⟨H,hH⟩ := expansion hr h₁ h₂ β l
  rw [h₃,map_zero,mul_zero,zero_add] at hH
  exact ⟨at_root hr _ _ _ _,_,hn,_,hH,by simp⟩

theorem Point.vanish18 [CharZero K] [IsAlgClosed K] (h : Point P Q J f z α β)
    (hg : Fits G z α β) (hv : Value P (G*Q) 12 512 18 u) : u = 0 := by
  obtain ⟨_,_,L,hw,_⟩ := hg.lead
  by_contra hn
  have ht := h.visible (p := 1) (k := 1) (d := 5) (by decide) (by decide) (by decide) (by decide)
    (i := 18) (v := u) (G := G) (by simpa using hv) hn (by simpa using hg.low)
    ⟨L,hw⟩ (by decide)
  exact absurd ht (by decide)

structure Test (G : Plane K) (a : K) : Prop where
  bound : Bound ordinary G 3
  odd : Congruent G 2 3
  first : border G = base a

theorem Frame.zero18 [CharZero K] [IsAlgClosed K] {g : Polynomial K}
    (h : Frame P Q a J f) (ho : Point P Q J g z α β)
    (t : Test G a) (hg : Fits G z α β) :
    Value (center a P) (center a G*center a Q) 12 512 18 0 := by
  obtain ⟨v,w,hv,hw,hs⟩ := h.balance (d := 51) (t.bound.mul h.second)
    (t.odd.mul h.right.parity) (i := 18) (by decide) (by decide) (by decide)
  rw [ho.vanish18 hg hv] at hs
  have he : w = 0 := by linear_combination hs/2
  rwa [map_mul,he] at hw

theorem parameters [CharZero K] (hn : a ≠ 0) (o b z α : K) :
    ∃ c d e l, Test (cubic a c d e l) a ∧ Fits (cubic a c d e l) o 0 b ∧
      3*a^2-a^2 ≠ 0 ∧ (3*a^2-a^2)*z+c*a^2+d = 0 ∧
        (3*a^2-a^2)*α+a*(3*z^2+2*c*z+e) = 0 := by
  let d := a^2*o
  let c := -2*z-o
  let e := -(2*a*α+3*z^2+2*c*z)
  let l := a^2*b-o^3-c*o^2-e*o
  let G := cubic a c d e l
  have ht : Test G a := ⟨cubic_bound a c d e l,cubic_odd a c d e l,cubic_border a c d e l⟩
  have h₀ : Fits G o 0 b := by
    have he : (3:K)*0^2-a^2 ≠ 0 := by simp [hn]
    simpa [G,center,subst_id] using fitted (r := 0) (α := 0) (β := b)
      (z := o) (a := a) (c := c) (d := d) (e := e) (l := l) (by ring) he
      (by unfold d; ring) (by ring) (by unfold l; ring)
  have hn' : 3*a^2-a^2 ≠ 0 := by
    rw [show 3*a^2-a^2 = 2*a^2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have h₁ : (3*a^2-a^2)*z+c*a^2+d = 0 := by unfold c d; ring
  have h₂ : (3*a^2-a^2)*α+a*(3*z^2+2*c*z+e) = 0 := by unfold e; ring
  exact ⟨c,d,e,l,ht,h₀,hn',h₁,h₂⟩

theorem Frame.interpolate [CharZero K] [IsAlgClosed K]
    {g j : Polynomial K} {o b : K} (h : Frame P Q a J f) (ho : Point P Q J g o 0 b)
    (ha : Point (center a P) (center a Q) J j z α β) :
    ∃ G, Test G a ∧ Fits G o 0 b ∧ Fits (center a G) z α β := by
  obtain ⟨c,d,e,l,ht,h₀,hn',h₁,h₂⟩ := parameters h.nz o b z α
  have hr : a^3-a^2*a = 0 := by ring
  obtain ⟨H,hH⟩ := expansion hr h₁ h₂ β l
  rw [show (7:ℕ) = 6+1 from rfl,pow_succ (x K) 6,mul_assoc (x K^6),← mul_add] at hH
  refine ⟨_,ht,h₀,fitted hr hn' h₁ h₂ ?_⟩
  exact ha.third (h.zero18 ho ht h₀) (at_root hr _ _ _ _) hH (by simp)

end J2.TwoForty.First
