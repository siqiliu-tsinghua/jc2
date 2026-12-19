module

public import J2.ThreeEightyFour.Table
public import J2.TripleSixteen.Spectrum
import J2.Cover.Masses

/-! # Four vanishing moments on the column with simple and triple poles -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles GD GD.Triples
open TripleSixteen (SimpleOrTriple early equation color)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : K[X]} {z J v : K} {j i g : ℕ}

open scoped Classical

theorem tests (h : Data 3 4 4 3 20 5 P Q R f J) (hs : SimpleOrTriple f)
    (hj : j < 4) : Test P Q (3*20) 40 5 j := by
  refine ⟨vertical (X^j),0,by simp,fun _ => rfl,?_⟩
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 288) rfl (F' := 384) rfl (by decide) (natDegree_X_pow _) (monic_X.pow _)
    (by omega) ?_
  intro p hp i hi
  exact ⟨X^p,monic_X.pow _,natDegree_X_pow _,fun _ => early h.toFace hs (by decide) (by omega)⟩

theorem zero_moments (h : Face 3 4 4 3 20 P Q f J) (hs : SimpleOrTriple f)
    (ht : ∀ j < 4, Test P Q (3*20) 40 5 j) :
    ∃ w : K → K, InitialMoments (group f 3) w 4 ∧
      ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z) := by
  refine h.group_moments (a := 5) (b := 4) (k := 3) (i := 5) (N := 40)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) rfl rfl (by decide) ht ?_
  intro z hz hn G v hv
  rw [show f.rootMultiplicity z = 1 by have := hs z hn; omega] at hv
  exact TripleSixteen.simple h le_rfl hv

variable {A H L S T : K[X]} {c : K} {n : ℕ} {xs : List K} {w : K → K}

structure Mother (n : ℕ) (A H L : K[X]) (c : K) : Prop where
  ma : A.Monic
  mh : H.Monic
  ml : L.Monic
  da : A.natDegree = n
  dh : H.natDegree + 3*n = 20
  dl : L.natDegree + 5 = 2*n
  cn : c ≠ 0
  clock : Relation A H L c

theorem factors (h : Clock 3 4 f S 1)
    (hf : f.Monic) (hd : f.natDegree = 20) (hn : xs.Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 3) (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1) :
    ∃ H L : Polynomial K, ∃ b : K, H.Monic ∧ L.Monic ∧ H.natDegree + 3*xs.length = 20 ∧
      L.natDegree + 5 = 2*xs.length ∧ f = core xs ^ 3 * H ∧
      b ≠ 0 ∧ Relation (core xs) H L b := by
  obtain ⟨H,hm,hf',hr⟩ := GD.Triples.split hf hn hx hy
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  rw [hr] at hs
  obtain ⟨L,hL⟩ := hs
  have hLm := ((monic xs).mul hm).of_mul_monic_left
    (show (core xs * H * L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  have ht := hd
  rw [hf',((monic xs).pow 3).natDegree_mul hm,natDegree_pow,GD.Triples.degree] at ht
  rw [hL] at hh
  have hs' : 1 < (core xs * H * L).natDegree := by
    rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,GD.Triples.degree]
    omega
  have h₉ := hh.degree (by omega) hs'
  rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,GD.Triples.degree] at h₉
  refine ⟨H,L,_,hm,hLm,by omega,by omega,hf',hh.source,?_⟩
  rw [hf'] at hh
  exact relation hh

omit [IsAlgClosed K] in
theorem Mother.gap (h : Mother n A H L c) :
    A^5-H*L^4 ≠ 0 ∧ (A^5-H*L^4).natDegree+14 = 5*n := by
  have hm := (h.ma.pow 3).mul h.mh
  have hn := (h.ma.mul h.mh).mul h.ml
  have he := h.clock
  have hs : Clock 3 4 (A^3 * H) (A * H * L) c := by
    refine ⟨by decide,by decide,hm.ne_zero,h.cn,?_⟩
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul]
    norm_num [map_ofNat]
    unfold Relation at he
    linear_combination (A^3*H)*he
  have ha := h.da
  have hh := h.dh
  have hl := h.dl
  have hd : (A*H*L).natDegree = 15 := by
    rw [(h.ma.mul h.mh).natDegree_mul h.ml,h.ma.natDegree_mul h.mh]
    omega
  obtain ⟨_,deg⟩ := hs.gap_degree hm hn
    (by rw [(h.ma.pow 3).natDegree_mul h.mh,natDegree_pow]; omega) (by omega)
  rw [hd,show (A*H*L)^4 - (A^3*H)^3 = -(A^4 * H^3 * (A^5-H*L^4)) by ring] at deg
  have hz : A^5 - H*L^4 ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero,neg_zero,natDegree_zero] at deg
    contradiction
  rw [natDegree_neg,natDegree_mul ((h.ma.pow 4).mul (h.mh.pow 3)).ne_zero hz,
    (h.ma.pow 4).natDegree_mul (h.mh.pow 3),natDegree_pow,natDegree_pow] at deg
  exact ⟨hz,by omega⟩

omit [IsAlgClosed K] in
theorem Mother.primitive (h : Mother n A H L c) :
    ∃ D : K[X], D.natDegree+14 = 5*n ∧ A*derivative D-5*derivative A*D = L^3 := by
  obtain ⟨_,deg⟩ := h.gap
  have he := h.clock
  refine ⟨C c⁻¹*(A^5-H*L^4),by rw [natDegree_C_mul (inv_ne_zero h.cn)]; omega,?_⟩
  rw [derivative_C_mul,derivative_sub,derivative_pow,derivative_mul,derivative_pow]
  norm_num [map_ofNat]
  have hc : C c⁻¹*C c = (1 : K[X]) := by rw [← map_mul,inv_mul_cancel₀ h.cn,map_one]
  unfold Relation at he
  linear_combination C c⁻¹*L^3*he + L^3*hc


structure Model (n : ℕ) (A H L T : K[X]) (c J : K) : Prop extends Mother n A H L c where
  simple : H.eval 0 = 0
  tn : T ≠ 0
  td : T.natDegree + 4 < n
  jn : J ≠ 0
  angle : A ∣ equation J (color A H T)

theorem locate (h : Face 3 4 4 3 20 P Q f J) (hs : SimpleOrTriple f)
    (hm : InitialMoments (group f 3) w 4)
    (hv : ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z))
    (hp : (group f 3).Nonempty) (h₀ : f.rootMultiplicity 0 = 1) :
    ∃ (H L T : K[X]) (c : K), ((group f 3).card = 5 ∨ (group f 3).card = 6) ∧
      f = nodes (group f 3)^3*H ∧
      (∀ z ∈ group f 3, T.eval z = w z*(derivative (nodes (group f 3))).eval z) ∧
      Model (group f 3).card (nodes (group f 3)) H L T c J := by
  have eq (z : K) (hz : z ∈ group f 3) :=
    TripleSixteen.weights h ((mem_group (by decide : 0 < 3)).mp hz) (hv z hz)
  have hw (z : K) (hz : z ∈ group f 3) := (eq z hz).ne h.jn
  obtain ⟨T,hd,ht⟩ := hm.interpolate hp hw
  have hn : T ≠ 0 := by
    obtain ⟨z,hz⟩ := hp
    intro he
    have := ht z hz
    rw [he,eval_zero] at this
    exact mul_ne_zero (hw z hz) (nodes_simple hz) this.symm
  obtain ⟨S,hh⟩ := h.clock
  let xs := (group f 3).toList
  obtain ⟨H,L,c,hH,hL,dh,dl,hf,hc,hr⟩ :=
    factors hh h.monic h.degree (Finset.nodup_toList (group f 3))
      (fun t ht => (mem_group (by decide : 0 < 3)).mp (Finset.mem_toList.mp ht))
      (fun t ht => hs t (fun he => ht (Finset.mem_toList.mpr ((mem_group (by decide)).mpr he))))
  have ha : core xs = nodes (group f 3) := by
    unfold core xs nodes
    rw [← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  change f = core xs^3 * H at hf
  change Relation (core xs) H L c at hr
  rw [ha] at hf hr
  rw [Finset.length_toList] at dh dl
  refine ⟨_,_,_,c,?_,hf,ht,⟨nodes_monic _,hH,hL,nodes_degree _,dh,dl,hc,hr⟩,?_,hn,hd,h.jn,?_⟩
  · omega
  · have ht : f.IsRoot 0 := (rootMultiplicity_pos h.monic.ne_zero).mp (by omega)
    rw [IsRoot,hf,eval_mul,eval_pow] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (nodes_eval (fun hz => by
      have := (mem_group (by decide : 0 < 3)).mp hz
      omega)))
  apply TripleSixteen.node_dvd
  intro z hz
  have he := eq z hz
  rw [nodes_amplitude hz hf] at he
  unfold TripleLaw at he
  simp only [equation,color,eval_add,eval_mul,eval_pow,eval_ofNat,eval_C,ht z hz]
  linear_combination he

theorem collect (h : Face 3 4 4 3 20 P Q f J) (hs : SimpleOrTriple f)
    (hm : InitialMoments (group f 3) w 4)
    (hv : ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z))
    (hp : (group f 3).Nonempty) (h₀ : f.rootMultiplicity 0 = 1) :
    ∃ (n : ℕ) (A H L T : K[X]) (c : K), (n = 5 ∨ n = 6) ∧ Model n A H L T c J := by
  obtain ⟨H,L,T,c,hd,_,_,he⟩ := locate h hs hm hv hp h₀
  exact ⟨_,_,H,L,T,c,hd,he⟩

variable {Z : Plane K} in
theorem multiplicities (h : Branch P Q Z z g 3 4 76 20 4 1 4 3 3) :
    SimpleOrTriple (GD.unitLeading (col Z)) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 76 20 4 1 4 3 3).corners 3 4 =
    [(0,[3,3,3,1,1,1,1,1,1,1,1,1,1]),(0,[3,3,3,3,1,1,1,1,1,1,1]),
      (0,[3,3,3,3,3,1,1,1,1]),(0,[3,3,3,3,3,3,1])]
    by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  obtain ⟨xs,_,_,hh,hl⟩ := Cover.large (h.column_positions ho) 1
  intro a ha
  by_cases he : a = 0
  · subst a
    have := (Cover.positive_zero h).2
    omega
  apply hl a he
  intro ht
  obtain ⟨hu,hv⟩ := hh a ht
  rcases hc with ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] at hu <;> simp at hu <;> omega

variable {Z : Plane K} in
theorem input (h : Branch P Q Z z 96 3 4 76 20 4 1 4 3 3) :
    ∃ (n : ℕ) (A H L T : K[X]) (c J : K), (n = 5 ∨ n = 6) ∧ Model n A H L T c J := by
  obtain ⟨U,V,R,J,d,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  have hs := multiplicities h
  obtain ⟨w,hm,hv⟩ := zero_moments d.toFace hs (fun _ => tests d hs)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  obtain ⟨n,A,B,L,T,c,hc⟩ := collect d.toFace hs hm hv
    ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩ (by omega)
  exact ⟨n,A,B,L,T,c,J,hc⟩

end J2.ThreeEightyFour.TripleColumn
