module

public import J2.Cluster.Forced
public import J2.Poles.Unit
public import J2.Path.Apply
public import J2.Local.TurnJac
public import J2.Local.Diagonal
public import J2.Transfer.Swap

/-! # The single twelvefold branch and its two double-point windows -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open Polynomial Poles Residue
open scoped Classical

open Cluster
variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}

structure Window (P : Plane K) (k : ℕ) (z : K) : Prop where
  total : Bound ordinary P (↑(15*k:ℕ))
  leading : Starts P (12*k)
  slope : Bound (inward 6 5) P (-↑(72*k:ℕ))
  inner : Bound (inward 2 3) (focus 6 5 (12*k) P) (-↑(4*k:ℕ))
  outer : Bound (inward 2 3) (center z (focus 6 5 (12*k) P)) (-↑(4*k:ℕ))

theorem low (h : Level (dir 1 1) P m) (z a : K) : Bound ordinary (tilt a (center z P)) m := by
  rw [show ordinary = dir 1 1 by funext i; fin_cases i <;> rfl]
  exact ((h.subst (bound_x K _) (bound_center (by decide) z)).tilt (by decide) a).mono (by simp)

variable [CharZero K] [IsAlgClosed K]

theorem doubles (h : Chart P Q 3 5 3 14 2) : Tie P Q 3 5 2 2 3 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 2 3) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

theorem windows (h : Chart (center z P) (center z Q) 3 5 15 4 12)
    (hn : Parent (center z P) 3 15 3)
    (hp : Level (dir 1 1) P 45) (hq : Level (dir 1 1) Q 75) :
    ∃ a w : K, w ≠ 0 ∧ Window (tilt a (center z P)) 3 w ∧ Window (tilt a (center z Q)) 5 w := by
  obtain ⟨U,V,l,m,d,e,path,h',t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 3 5 15 4 3 0 1 12 = [⟨6,5,3,14,2,[2]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨w,hw,hk⟩ := Cluster.realize (g.col_ne t.bp) ho (n := 2) (by simp [hl])
  obtain ⟨a,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  have hi := doubles (h'.child t u g 0 h₀ (by decide))
  have hv := doubles (h'.child t u g w hk (by decide))
  simp only [centerFace,map_zero,add_zero,subst_id] at hi
  exact ⟨a,w,hw,⟨low hp z a,h'.first,t.first,hi.first,hv.first⟩,
    low hq z a,h'.second,t.second,hi.second,hv.second⟩

end J2.Twelve375
