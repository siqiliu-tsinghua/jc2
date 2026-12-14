module

public import J2.TwoForty.Eleven.Finite
public import J2.Good.Projective

/-! # Projective specialization of the two moment equations at 19 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial IsLocalRing

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem map_seq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : Polynomial R) :
    φ ∘ p.coeff = (p.map φ).coeff := by ext; simp

def point {R : Type*} [CommRing R] (p : Polynomial R) (u v d : R) : Params R :=
  ⟨p.coeff,u,v,d⟩

theorem project (A : ValuationSubring K)
    (F G : Polynomial A) (U : Polynomial K) (u v : K) (hU : U.natDegree ≤ 13)
    (hs : System (F.map A.subtype).coeff (G.map A.subtype).coeff (point U u v 1)) :
    ∃ w : Params (ResidueField A), Short w ∧ ¬ Zero w ∧
      System (F.map (residue A)).coeff (G.map (residue A)).coeff w := by
  let z : Fin 3 → K := ![u,v,1]
  obtain ⟨d,y,W,hd,hy,hW,hn⟩ := Good.projective A
    (u := z) ⟨2,one_ne_zero⟩ U
  let x := point W (y 0) (y 1) (y 2)
  have hx : x.map A.subtype = combine d 0 (point U u v 1) (point U u v 1) := by
    simp only [x,Params.map,point,map_seq,hW,combine,zero_mul,add_zero,hy,z]
    congr 1
    · ext; simp
    all_goals simp [mul_comm]
  have hv : System F.coeff G.coeff x := by
    apply of_map A.subtype A.subtype_injective
    rw [map_seq,map_seq,hx]
    exact hs.scaled d
  refine ⟨x.map (residue A),?_,?_,by rw [← map_seq,← map_seq]; exact hv.map _⟩
  · have hl : W.natDegree ≤ 13 := by
      rw [← natDegree_map_eq_of_injective A.subtype_injective,hW]
      exact (natDegree_C_mul_le ..).trans hU
    intro i hi
    change residue A (W.coeff i) = 0
    rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rintro ⟨hh,hu,hv',hd'⟩
  rcases hn with ⟨i,hi⟩|hn
  · apply hi
    fin_cases i
    · exact hu
    · exact hv'
    · exact hd'
  apply hn
  ext i
  rw [coeff_map,coeff_zero]
  exact hh i

theorem obstruction [CharZero K] {f g : Polynomial K} (hc : Eleven.Corner f g)
    (hs : ∀ d : K, d ≠ 0 → ∃ (U : Polynomial K) (u v : K), U.natDegree ≤ 13 ∧
      System (Good.dilate d f).coeff (Good.dilate d g).coeff (point U u v 1)) : False := by
  obtain ⟨A,d,F,G,hA,hd,hF,hG,h⟩ := hc.normalized
  obtain ⟨U,u,v,hU,ht⟩ := hs d hd
  rw [← hF,← hG] at ht
  obtain ⟨w,hw,hn,he⟩ := project A F G U u v hU ht
  apply hn
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at he
    exact Table.exclude Table.first he hw
  rw [ha,hb] at he
  exact Table.exclude Table.second he hw

end J2.TwoForty.AtEleven
