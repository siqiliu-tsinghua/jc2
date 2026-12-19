module

public import J2.ThreeEightyFour.TripleUniform
import J2.ThreeEightyFour.TripleCorrection
import J2.Cover.Masses

/-! # A monic linear remainder in the equation of the triple nodes -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles GD GD.Triples

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G : Plane K} {J z t c α : K} {f A H L T : K[X]}
    {w : K → K} {s : Finset K} {n : ℕ}

open scoped Classical
open TripleSixteen (SimpleOrTriple)

structure System (n : ℕ) (A H L T R : K[X]) (c α : K) : Prop extends Mother n A H L c where
  an : α ≠ 0
  mt : T.Monic
  td : T.natDegree+5 ≤ n
  rd : R.natDegree+5 ≤ n
  split : H*T^5 = C α*L+A*R

omit [CharZero K] [IsAlgClosed K] in
theorem Model.normalize (h : Model n A H L T c J)
    (ha : α ≠ 0) (hd : A ∣ H*T^5-C α*L) :
    ∃ U R β, System n A H L U R c β := by
  let a := T.leadingCoeff⁻¹
  have hu : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr h.tn)
  have hv := unit_monic h.tn
  have ht : (unitLeading T).natDegree+5 ≤ n := by rw [unit_degree h.tn];exact h.td
  have hb := mul_ne_zero ha (pow_ne_zero 5 hu)
  have he : A ∣ H*(unitLeading T)^5-C (α*a^5)*L := by
    rw [show H*(unitLeading T)^5-C (α*a^5)*L = (H*T^5-C α*L)*C a^5 by
      rw [map_mul,map_pow,unitLeading];unfold a;ring]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨R,hr⟩ := he
  refine ⟨_,R,_,h.toMother,hb,hv,ht,?_,by rw [← hr];ring⟩
  by_cases hz : R = 0
  · rw [hz,natDegree_zero]
    omega
  have hh := natDegree_sub_le (H*(unitLeading T)^5) (C (α*a^5)*L)
  rw [hr,natDegree_mul h.ma.ne_zero hz,h.da,h.mh.natDegree_mul (hv.pow 5),
    natDegree_pow,natDegree_C_mul hb] at hh
  have := h.dh
  have := h.dl
  omega

omit [IsAlgClosed K] in
theorem Model.common (h : Model n (nodes s) H L T c J)
    (hf : f = (nodes s)^3*H) (ht : ∀ z ∈ s, T.eval z = w z*(derivative (nodes s)).eval z)
    (hs : s.Nonempty) (hv : ∀ z ∈ s, Sample P Q f z J (w z) t) :
    ∃ α : K, α ≠ 0 ∧ nodes s ∣ H*T^5-C α*L := by
  obtain ⟨y,hy⟩ := hs
  have hn : t ≠ 0 := fun he => h.jn (by rw [(hv y hy).color,he];ring)
  have hd := mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn) h.cn
  refine ⟨-J/(2*t*c),div_ne_zero (neg_ne_zero.mpr h.jn) hd,TripleSixteen.node_dvd ?_⟩
  intro z hz
  have hb := congrArg (eval z) h.clock
  simp only [eval_sub,eval_mul,eval_ofNat,eval_C,vanishing_nodes hz,zero_mul,sub_zero] at hb
  have he := (hv z hz).color
  rw [nodes_amplitude hz hf] at he
  rw [eval_sub,eval_mul,eval_pow,eval_mul,eval_C,ht z hz]
  apply mul_right_cancel₀ hd
  rw [sub_mul,mul_right_comm (-J/(2*t*c)),div_mul_cancel₀ _ hd]
  linear_combination L.eval z*he - 2*t*H.eval z*(w z*(derivative (nodes s)).eval z)^5*hb

theorem system_of_data (h : Data 3 4 4 3 20 5 P Q G f J) (hs : SimpleOrTriple f)
    (hp : (group f 3).Nonempty) (h₀ : f.rootMultiplicity 0 = 1) :
    ∃ (n : ℕ) (A H L T R : K[X]) (c α : K), (n = 5 ∨ n = 6) ∧ System n A H L T R c α := by
  obtain ⟨V,S,d,hc⟩ := corrected h h₀
  obtain ⟨w,hm,hv⟩ := zero_moments d.toFace hs (fun _ => tests d hs)
  obtain ⟨H,L,T,c,hn,hf,ht,r⟩ := locate d.toFace hs hm hv hp h₀
  obtain ⟨a,ha⟩ := samples d.toFace hc hv
  obtain ⟨z,hz⟩ := hp
  have hu := uniform d hs ha hm (by have := r.td;omega) ht (by omega) hz
  obtain ⟨α,hα,hd⟩ := r.common (P := P) (Q := V) (t := a z) hf ht ⟨z,hz⟩
    (fun y hy => by rw [← hu y hy];exact ha y hy)
  obtain ⟨U,R,β,hw⟩ := r.normalize hα hd
  exact ⟨_,_,_,_,_,_,_,_,hn,hw⟩

theorem system (h : Branch P Q G z 96 3 4 76 20 4 1 4 3 3) :
    ∃ (n : ℕ) (A H L T R : K[X]) (c α : K), (n = 5 ∨ n = 6) ∧ System n A H L T R c α := by
  obtain ⟨U,V,R,J,d,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  exact system_of_data d (multiplicities h)
    ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩ (by omega)

end J2.ThreeEightyFour.TripleColumn
