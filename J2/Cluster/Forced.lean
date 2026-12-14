module

public import J2.Cluster.Unique
public import J2.Residue.GridCarry

/-! # Forcing a terminal slope and isolating the first quadratic translation -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

open Cluster
variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}
    {r s c k D A B n a b d : ℕ} {i j : ℤ}

theorem Chart.forced_grid [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hn : Parent P r D n) (hp : Grid P A B i) (hq : Grid Q A B j)
    (ht : live r s D c n A B k = [])
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1)) :
    ∃ U V, Shifts r s c k P Q U V ∧ Chart U V r s D c k ∧ Tie U V r s k a b := by
  obtain ⟨U,V,l,m,f,g,path,h',t,u,h₀|⟨hlt,H,w,hm⟩⟩ := h.resolve
  · have hh := u.critical_eq h₀ h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)
    have hk : 0 < (r+s)*k-1 := by
      have hl := Nat.le_mul_of_pos_right (r+s) h.kp
      have := h.left
      omega
    have hd : m*a = l*b := by
      apply Nat.mul_right_cancel hk
      rw [mul_assoc,← he,mul_left_comm,hh,mul_assoc,mul_left_comm]
    obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime hc hd
    exact ⟨_,_,path,h',t⟩
  obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
  obtain ⟨_,_,hl⟩ := Cluster.split h' (transfer hn path.border_eq.1) hp' hq' t u hlt w hm
  simp [ht] at hl

/-- When the first allowed translation is quadratic, preserve its coefficient
exactly and keep the rest of the translation beyond the specified order. -/
theorem Shifts.grid_second (path : Shifts r s c k P Q U V) (g : Chart P Q r s D c k)
    (hp : Grid P A B i) (hd : 2 ≤ d)
    (hg : ∀ a, 0 < a → B ∣ a+A → a = 2 ∨ d ≤ a) :
    ∃ β T, Carry P Q U V 0 (C β+x K^(d-2)*T) := by
  induction path with
  | refl =>
    refine ⟨0,0,?_⟩
    intro G m N l v _ h
    simpa using h
  | @push U V H a z path t _ s hz ih =>
    obtain ⟨β,T,h⟩ := ih
    have h₀ := path.grid g hp
    have hh : idx 0 (r*k) ∈ U.support := by
      have he : Starts U (r*k) := by
        constructor <;> rw [path.border_eq.1]
        · exact g.first.ne
        exact g.first.ord
      exact he.mem
    let S := subst (x K) (shiftY a z) T
    obtain ⟨b,L,he⟩ : ∃ b L, shiftY a z+C 0*x K+x K^2*(C β+x K^(d-2)*S) =
        y K+C 0*x K+x K^2*(C b+x K^(d-2)*L) := by
      rcases hg a t.ap (h₀.pure s hz g.rp g.kp hh) with ha|ha
      · exact ⟨z+β,S,by rw [shiftY,ha,map_add]; ring⟩
      exact ⟨β,S+C z*x K^(a-d),by
        rw [shiftY,show x K^a = x K^2*x K^(d-2)*x K^(a-d) by
          rw [← pow_add,← pow_add,show 2+(d-2)+(a-d) = a by omega]]
        ring⟩
    refine ⟨b,L,?_⟩
    intro G m N l v hm hv
    have hw := (h hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,subst_x,map_add,subst_C,map_mul,map_pow,subst_x,he] at hw
    exact hw

end J2
