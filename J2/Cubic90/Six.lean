module

public import J2.Cubic90.Five

/-! # A forced integral split and the first nonzero term at order 35 -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

open Cluster CommonRow Opposite
variable [CharZero K] [IsAlgClosed K]

theorem split (h : Data90 P Q R f J) (hz : f.rootMultiplicity z = 6)
    (ho : f.rootMultiplicity 0 = 3) :
    ∃ (U V H : Plane K) (t : K), Shifts 2 3 7 6 (center z P) (center z Q) U V ∧
      Chart U V 2 3 30 7 6 ∧ Tie U V 2 3 6 3 1 ∧ Cut 2 3 30 7 6 3 1 12 4 ∧
      Split U V H 2 3 6 3 1 ∧ (col H).rootMultiplicity t = 5 := by
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := z) (by omega) (by omega)
  have hl := hi.mem h.toFace (l := [3,6]) (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact ⟨0,ho⟩
    exact ⟨z,hz⟩) 1
  rw [show candidates 1 2 3 30 7 [3,6] = [140] by decide +kernel,List.mem_singleton] at hl
  subst i
  obtain ⟨U,V,H,a,b,d,e,L,path,hu,t,c,sp,ht,hm⟩ := hi.choices hz
    (h.chart hz (by decide))
    (parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq ho) _) (by decide +kernel)
  have hh : ((live 2 3 30 7 3 0 1 6).filter (compatible 2 3 30 140)).all (fun q =>
      decide (q.a = 3 ∧ q.b = 1 ∧ q.d = 12 ∧ q.e = 4 ∧ 5 ∈ q.zero::q.orders)) = true := by
    decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,he⟩ := of_decide_eq_true (List.all_eq_true.mp hh _ hm)
  rcases List.mem_cons.mp he with he|he
  · exact ⟨U,V,H,0,path,hu,t,c,sp,he.symm⟩
  obtain ⟨w,_,hw⟩ := Cluster.realize (sp.col_ne t.bp) ht he
  exact ⟨U,V,H,w,path,hu,t,c,sp,hw⟩

theorem six (h : Data90 P Q R f J) (hz : f.rootMultiplicity z = 6)
    (ho : f.rootMultiplicity 0 = 3) : ∃ p : K[X], p.eval 0 = z ∧ Cell P Q z 12 p 35 35 := by
  obtain ⟨U,V,H,t,path,hu,tie,c,sp,ht⟩ := split h hz ho
  obtain ⟨α,F,hF⟩ := path.drift
  refine ⟨C z+C α*X+X^2*F,by simp,?_⟩
  intro G i j v hj hi hd hv _
  obtain ⟨W,hW,x,hx,hb⟩ := hd.travel tie.ap tie.bp (travel 3 1 z α F)
  rcases lt_or_ge i (21+3*j) with he|he
  · have hv' := hF.early hv (by decide) tie.ap tie.bp tie.first tie.second
      (d := 3*j) ⟨_,hW⟩ (by omega) (by omega)
    rw [hv']
    simp; omega
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le he
  have hy : AtIndex (focus 3 1 12 U) (y K^j*W*focus 3 1 18 V) 12 160 l v :=
    hF.descend hv (by decide) tie.ap tie.bp tie.first tie.second hW (by omega) (by omega)
  have hh := child hu tie c sp ht (by omega) hy
  have hc := hu.child tie c sp t ht (by decide)
  rcases (show l ≤ 14 by omega).eq_or_lt with rfl|hl
  · have hj : j = 0 := by omega
    subst j
    rw [pow_zero,one_mul] at hh
    refine ⟨fun _ => by omega,fun _ hv => ?_⟩
    subst v
    exact five hc (by rw [hb,eval_C]; exact hx) hh
  have hv' := weight_early hc (a := 7) (b := 3) (by decide +kernel)
    (by decide) rfl (by omega) (by decide) hh
  rw [hv']
  simp; omega

end J2.Cubic90
