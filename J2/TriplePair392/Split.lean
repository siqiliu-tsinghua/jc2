module

public import J2.Sixfold392.Input
public import J2.Sixfold.Profile
public import J2.Sixfold.Rows

/-! # Two triples on the first split in the ratio five to seven -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Opposite Cluster

def Triple (P : Plane K) (e : ℕ) : Prop :=
  Bound (inward 13 5) P (-(↑(69*e:ℕ):ℤ)) ∧
  Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) P (-(↑(2*(e*6):ℕ):ℤ))

private theorem from_child (h : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) P (-((↑(2:ℕ):ℤ)*(e*6:ℕ))))
    (ht : Bound (inward (↑(3:ℕ)) (↑(5:ℕ))) (child 2 1 e u P) (-((↑(3:ℕ):ℤ)*(e*3:ℕ)))) :
    Triple (near 0 0 u P) e := by
  have he : zoom 2 1 (near 0 0 u P) = x K^(2*(e*6))*child 2 1 e u P := by
    have he' : zoom 2 1 (near 0 0 u P) = center u (zoom 2 1 P) := by
      simp only [zoom,near,center,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
      congr 2
      ring
    rw [he']
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h,center,map_mul,map_pow,subst_x]
    simp [child,centerFace]
  have hb := combine he ht (by decide) (by decide)
  rw [show 5*(2*(e*6))+3*(e*3) = 69*e by omega] at hb
  exact ⟨hb,Sixfold.weight ⟨_,he⟩ (by decide)⟩


variable [CharZero K] [IsAlgClosed K]

private theorem split (h : Chart P Q 5 7 14 5 6) :
    ∃ U V, Shifts 5 7 5 6 P Q U V ∧ Tie U V 5 7 6 2 1 ∧ ∃ z w : K, z ≠ w ∧
      Chart (child 2 1 5 z U) (child 2 1 7 z V) 5 7 2 3 3 ∧
      Chart (child 2 1 5 w U) (child 2 1 7 w V) 5 7 2 3 3 := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn : Parent U 5 14 14 := fun _ _ h _ => h
  obtain ⟨L,ho,hc⟩ := Cluster.split h' hn (grid_one _) (grid_one _) t u hlt hH hm
  have eq : live 5 7 14 5 14 0 1 6 =
      [⟨2,1,2,3,3,[3]⟩, ⟨2,1,2,3,0,[3,3]⟩] := by decide +kernel
  simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hc
  refine ⟨U,V,path,?_⟩
  have hn' := hH.col_ne t.bp
  rcases hc with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩
  · obtain ⟨z,hz,hz'⟩ := Cluster.realize hn' ho (show 3 ∈ masses L by simp [hl])
    exact ⟨t,z,0,hz,h'.child t u hH z hz' (by decide),h'.child t u hH 0 h₀ (by decide)⟩
  · obtain ⟨z,w,hne,hz,hw⟩ := Sixfold.pair hn' ho hl
    exact ⟨t,z,w,hne,h'.child t u hH z hz (by decide),h'.child t u hH w hw (by decide)⟩

private theorem forced (h : Chart P Q 5 7 2 3 3) : Tie P Q 5 7 3 3 5 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 3 5) (by decide)
  obtain ⟨rfl,rfl⟩ := same path t (by decide)
  exact t

theorem profile (h : Chart (center a P) (center a Q) 5 7 14 5 6) :
    ∃ t u v, u ≠ v ∧ Triple (near a t u P) 5 ∧ Triple (near a t u Q) 7 ∧
      Triple (near a t v P) 5 ∧ Triple (near a t v Q) 7 := by
  obtain ⟨U,V,path,t,z,w,hne,hz,hw⟩ := split h
  obtain ⟨v,rfl,rfl⟩ := linear path t (by decide)
  refine ⟨v,z,w,hne,?_⟩
  simp only [← at_line a v]
  exact ⟨from_child t.first (forced hz).first,from_child t.second (forced hz).second,
    from_child t.first (forced hw).first,from_child t.second (forced hw).second⟩

end J2.TriplePair392
