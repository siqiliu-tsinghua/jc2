module

public import J2.ThreeEightyFour.Table
public import J2.Path.RowSite
public import J2.Residue.Finite
public import J2.Residue.Center

/-! # The two horizontal places and the first reverse bound -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial Opposite Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

abbrev Site (P Q : Plane K) := ∃ H z, Branch P Q H z 96 3 4 40 16 8 3 8 5 5

structure Pair (P Q : Plane K) (b : K) : Prop where
  bn : b ≠ 0
  left : Site P Q
  right : Site (translateX b P) (translateX b Q)
  hp : Bound (axis 1) P 48
  hq : Bound (axis 1) Q 64
  rp : Bound (dir 1 (-2)) P 144
  rq : Bound (dir 1 (-2)) Q 192
  mp : idx 240 48 ∈ P.support
  mq : idx 320 64 ∈ Q.support

theorem other (g : Routed P Q H z 3 4 80 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩) : ∃ b : K, b ≠ 0 ∧
    Site (translateX b P) (translateX b Q) := by
  have hs : rowSites (afterNine 384 384) 3 4 80 16 40 =
      [(⟨40,16,8,3,8,5,5⟩, ⟨40,8,[]⟩)] := by
    rw [to384]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have he : (row T).rootMultiplicity 0 = 40 := h.order_zero g.centered
  have ht : 40 ∈ masses (row T) := (masses_mem _).mpr
    ⟨0,(GD.root_mem h.ne).mpr (by rw [he]; decide),he⟩
  have hb : Branch (translateX 0 P) (translateX 0 Q) H z 96 3 4 40 16 8 3 8 5 5 := by
    simpa [translateX] using g.toBranch
  have hu : masses (row T) ∈ (Sieve.rows 80 16 8 5).filter (·.contains 40) :=
    List.mem_filter.mpr ⟨h.rows hb,List.contains_iff_mem.mpr ht⟩
  rw [show (Sieve.rows 80 16 8 5).filter (·.contains 40) = [[40,40]] by decide +kernel,
    List.mem_singleton] at hu
  have hg : Gaps 1 (row T) := by intro i j _ _ hij; omega
  obtain ⟨b,bn,hm,_⟩ := hg.order_at_zero h.ne (by rw [he,h.degree]; decide)
  have ht' : (row T).rootMultiplicity b ∈ masses (row T) :=
    (masses_mem _).mpr ⟨b,(GD.root_mem h.ne).mpr hm,rfl⟩
  simp [hu] at ht'
  obtain ⟨H',z',M,B,u,v,D,c,k,path,q,_,hmem⟩ :=
    h.row_site g.centered (by decide) (t := b) (by rw [ht']; decide)
      (lo := 384) (hi := 384) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hmem
  rcases hmem with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨b,bn,H',z',q.toBranch⟩

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_edge {p k l r : ℕ} (hp : Bound (axis 1) P (↑(r*16:ℕ)))
    (ht : Top (reverseDir p k) P (↑(r*l:ℕ)))
    (hw : (l:ℤ) = (p:ℤ)*80-k*16) (h₀ : 0 < p) (h₁ : 2*p ≤ k) :
    Bound (dir 1 (-2)) P (↑(r*48:ℕ)) := by
  intro i hi
  have h := ht.bound i hi
  have h' := hp i hi
  rw [reverseDir,wt_dir,Nat.cast_mul,hw] at h
  rw [wt_axis] at h'
  rw [wt_dir]
  push_cast at h' ⊢
  apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr h₀)
  have h₃ := mul_le_mul_of_nonneg_left h' (show (0:ℤ) ≤ k-2*p by omega)
  linear_combination h+h₃

theorem input (g : Routed P Q H z 3 4 80 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩) : ∃ R S b, Pair (K := K) R S b := by
  obtain ⟨b,bn,F,t,hf⟩ := other g
  obtain ⟨T,c,G,p,k,l,h,_,hm⟩ := g.reverse
  have h₀ := List.all_eq_true.mp (show (marks 80 16 8 1).all
    (fun v => decide (2*v.p ≤ v.k)) = true by decide +kernel) _ hm
  have h₁ : 2*p ≤ k := of_decide_eq_true h₀
  have hl := Opposite.shift_branch g.toBranch c
  have hr := Opposite.shift_branch hf c
  have hc (R : Plane K) : shift c (translateX b R) = translateX b (shift c R) := by
    simp [shift,translateX,subst_subst]
  rw [hc,hc] at hr
  obtain ⟨hp,hp'⟩ := shift_face (g.minimal.horizontal g.centered.left) (by decide) c
  obtain ⟨hq,hq'⟩ := shift_face (g.minimal.horizontal_right g.centered.right) (by decide) c
  refine ⟨_,_,b,bn,⟨_,_,hl⟩,⟨_,_,hr⟩,hp.bound,hq.bound,
    reverse_edge hp.bound h.first h.weight h.pp h₁,
    reverse_edge hq.bound h.second h.weight h.pp h₁,?_,?_⟩
  · exact (mem_face_iff.mp (hp'.symm ▸
      (mem_face_iff.mpr ⟨(mem_face_iff.mp g.centered.left.mem).1,
        by rw [wt_axis,idx_right]⟩) :
      idx 240 48 ∈ (face (axis 1) (↑(3*16:ℕ)) (shift c P)).support)).1
  exact (mem_face_iff.mp (hq'.symm ▸
    (mem_face_iff.mpr ⟨(mem_face_iff.mp g.centered.right.mem).1,
      by rw [wt_axis,idx_right]⟩) :
    idx 320 64 ∈ (face (axis 1) (↑(4*16:ℕ)) (shift c Q)).support)).1

end J2.ThreeEightyFour.Triad
