module

public import J2.Sixfold.Frame

/-! # The 42/14 branch at (168,224) and the simple root at depth 8/3 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open MvPolynomial Residue Cover OneForty Sixfold Cluster

open scoped Classical

variable {K : Type*} [Field K] {P Q U V : Plane K} {e : ℕ} {a t u c d J : K}

def Deep (P : Plane K) (e : ℕ) := Bound (inward 8 3) P (-(↑(41*e:ℕ):ℤ))

theorem deep (h : Bound (inward (↑(11:ℕ)) (↑(5:ℕ))) P (-((↑(11:ℕ):ℤ)*(e*6:ℕ))))
    (hs : Starts (child 11 5 e 0 P) (e*1))
    (ht : Bound (inward (↑(7:ℕ)) (↑(3:ℕ))) (child 11 5 e 0 P) (-((↑(7:ℕ):ℤ)*(e*1:ℕ)))) :
    Third P e ∧ Deep P e := by
  have he : zoom 11 5 P = x K^(11*(e*6))*child 11 5 e 0 P := by
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h]
    simp [child,centerFace]
  have hb := combine he ht (by decide) (by decide)
  refine ⟨Sixfold.third h hs ?_,?_⟩
  · intro m hm
    have hh := ht _ hm
    rw [wt_inward] at hh ⊢
    omega
  · intro m hm
    have hh := hb _ hm
    rw [wt_inward] at hh ⊢
    omega

variable [CharZero K]

theorem read (h : Side P e a c d) (ha : a ≠ 0) (hh : Deep (near a t u P) e) :
    Bound (dir 3 (-2)) (out a t u e P) e :=
  (h.read ha (by decide : 2 < 3*2) (n := e) (m := 41*e) (by omega)
    (show zoom (3*2+2) 3 (near a t u P) = _ from zoom_eq (a := 8) (b := 3) hh)).bound

variable [IsAlgClosed K]

theorem single (h : Chart P Q 3 4 4 14 1) {w : ℤ} (hp : Grid P 11 5 w) :
    Tie P Q 3 4 1 7 3 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 7 3) (by decide)
  cases path with
  | refl => exact t
  | @push A B F n z path t₀ _ H hz =>
    have hl := H.after t₀ hz t
    have hn : n ≤ 2 := by omega
    cases path with
    | refl =>
      have := hp.pure H hz h.rp h.kp h.first.mem
      omega
    | @push A' B' F' m z' path' t' _ H' hz' =>
      have hl' := H'.after t' hz' t₀
      have hm : m = 1 := by have := t'.ap; omega
      subst m
      obtain ⟨rfl,rfl⟩ := same path' t' le_rfl
      exact absurd (hp.pure H' hz' h.rp h.kp h.first.mem) (by decide)

theorem profile (h : Chart (center a P) (center a Q) 3 4 14 5 6) :
    ∃ t u, (Third (near a t u P) 3 ∧ Deep (near a t u P) 3) ∧
      (Third (near a t u Q) 4 ∧ Deep (near a t u Q) 4) := by
  obtain ⟨U,V,i,j,d,e,path,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 3 14 14 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) t u hlt hH hm
  have eq : live 3 4 14 5 14 0 1 6 = [⟨11,5,4,14,1,[1]⟩] := by decide +kernel
  simp only [eq,List.mem_singleton,Choice.mk.injEq] at hc
  obtain ⟨rfl,rfl,rfl,rfl,h₀,_⟩ := hc
  have hg := h'.child t u hH 0 h₀ (by decide)
  obtain ⟨z,w,rfl,rfl⟩ := quadratic path t (by decide)
  have t' := single hg ((grid_one _).zero_child t.first)
  refine ⟨z,w,?_⟩
  rw [← at_center,← at_center a z w Q]
  exact ⟨deep t.first hg.first t'.first,deep t.second hg.second t'.second⟩

structure Input (P Q : Plane K) (a c d J t u : K) : Prop where
  left : Side P 3 a c d
  right : Side Q 4 a c d
  an : a ≠ 0
  jn : J ≠ 0
  eqn : localJac 42 56 P Q = C J*x K^93
  first : Double (out a t u 3 P) 3
  second : Double (out a t u 4 Q) 4
  lower : Bound (dir 3 (-2)) (out a t u 3 P) 3

theorem input {H : Plane K} {z : K} (h : Branch P Q H z 56 3 4 42 14 7 2 14 5 6) :
    ∃ (U V : Plane K) (a c d J t u : K), Input U V a c d J t u := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := Cover.input_keep h (by decide) rfl (by decide) (by decide)
    (by norm_num; intros; omega) (R := fun F G => ∃ p q, Regular F 3 p q ∧ Regular G 4 p q)
    (fun b d => ⟨0,0,original h.leading_left.bound b,original h.leading_right.bound d⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hh := g.chart (ho a rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,u,⟨hp,hp'⟩,hq,_⟩ := profile hh
  have hP : Side U 3 a c d := ⟨⟨g.left,g.first⟩,h₁,hh.first⟩
  have hQ : Side V 4 a c d := ⟨⟨g.right,g.second⟩,h₂,hh.second⟩
  exact ⟨U,V,a,c,d,J,t,u,hP,hQ,ha,g.axis.jn,g.axis.equation,hP.third ha (by decide) hp,
    hQ.third ha (by decide) hq,read hP ha hp'⟩

end J2.TwoTwentyFour.Seventh
