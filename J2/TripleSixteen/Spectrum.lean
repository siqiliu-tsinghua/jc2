module

public import J2.TripleSixteen.Mother

/-! # The remaining four-root and five-root equations -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Residue Poles GD.Triples

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R G : Plane K} {f : K[X]} {z J v : K} {j i : ℕ}

variable {s : Finset K} {w : K → K} {A H L T : K[X]} {c : K}

/-- At a triple root the interpolation numerator is the residue
times the derivative of the monic polynomial of all triple roots. -/
def color (A H T : K[X]) := derivative A*H^2*T^5

def equation (J : K) (B : K[X]) := 3*C J^2+60*C J*B+100*B^2

structure Model (n : ℕ) (A H L T : K[X]) (c J : K) : Prop extends Mother n A H L c where
  simple : H.eval 0 = 0
  tn : T ≠ 0
  td : T.natDegree + 3 < n
  jn : J ≠ 0
  angle : A ∣ equation J (color A H T)

theorem weights {B : ℕ} (h : Face 3 4 4 3 B P Q f J) (hz : f.rootMultiplicity z = 3)
    (hw : Value (center z P) (center z Q) 9 40 5 v) :
    TripleLaw J (amplitude f 3 z) v := by
  obtain ⟨G,hG,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  rw [amplitude_factor hG]
  exact triple_value (h.chart hz (by decide)) h.first h.second (h.centered z)
    (by decide) rfl rfl (by decide +kernel) (by decide) hG hn hw

omit [CharZero K] [IsAlgClosed K] in
theorem node_dvd (he : ∀ t ∈ s, A.eval t = 0) : nodes s ∣ A := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp [nodes]
  | @insert t s hn ih =>
    obtain ⟨B,hB⟩ := dvd_iff_isRoot.mpr (show A.IsRoot t from he t (by simp))
    rw [nodes,Finset.prod_insert hn,hB]
    apply mul_dvd_mul_left
    apply ih
    intro z hz
    have ht := he z (Finset.mem_insert_of_mem hz)
    rw [hB,eval_mul,eval_sub,eval_X,eval_C] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))

theorem collect (h : Face 3 4 4 3 16 P Q f J) (hs : SimpleOrTriple f)
    (hm : InitialMoments (group f 3) w 3)
    (hv : ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z))
    (hp : (group f 3).Nonempty) (h₀ : f.rootMultiplicity 0 = 1) :
    ∃ (n : ℕ) (A H L T : K[X]) (c : K), (n = 4 ∨ n = 5) ∧ Model n A H L T c J := by
  have eq (z : K) (hz : z ∈ group f 3) :=
    weights h ((mem_group (by decide : 0 < 3)).mp hz) (hv z hz)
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
  refine ⟨_,_,_,_,_,c,?_,⟨nodes_monic _,hH,hL,nodes_degree _,dh,dl,hc,hr⟩,?_,hn,hd,h.jn,?_⟩
  · omega
  · have ht : f.IsRoot 0 := (rootMultiplicity_pos h.monic.ne_zero).mp (by omega)
    rw [IsRoot,hf,eval_mul,eval_pow] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (nodes_eval (fun hz => by
      have := (mem_group (by decide : 0 < 3)).mp hz
      omega)))
  apply node_dvd
  intro z hz
  have he := eq z hz
  rw [nodes_amplitude hz hf] at he
  unfold TripleLaw at he
  simp only [equation,color,eval_add,eval_mul,eval_pow,eval_ofNat,eval_C,ht z hz]
  linear_combination he

end J2.TripleSixteen
