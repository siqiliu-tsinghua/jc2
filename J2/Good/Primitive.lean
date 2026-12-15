module

public import J2.Good.Family

/-! # Cancellation of a primitive polynomial over a valuation ring -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g h : K[X]} {F G H : Polynomial (ResidueField A)} {v : K}

namespace RedPoly

theorem of_coeff (hc : ∀ j, Red A (f.coeff j) (F.coeff j)) : RedPoly A f F := by
  obtain ⟨W,hW⟩ := lift_multiple (A := A) (p := f) (d := 1) (fun i _ => by
    rw [mul_one]; exact (hc i).mem)
  rw [map_one,one_mul] at hW
  have hu : RedPoly A f (W.map (residue A)) := ⟨_,hW,rfl⟩
  exact Polynomial.ext (fun j => (hu.coeff _).unique (hc j)) ▸ hu

theorem of_integral (hc : ∀ j, f.coeff j ∈ A) : ∃ F, RedPoly A f F := by
  obtain ⟨W,hW⟩ := lift_multiple (A := A) (p := f) (d := 1) (fun i _ => by
    rw [mul_one]; exact hc i)
  rw [map_one,one_mul] at hW
  exact ⟨_,W,hW,rfl⟩

variable [IsAlgClosed K]

theorem primitive (A : ValuationSubring K) (hf : f ≠ 0) :
    ∃ v F, v ≠ 0 ∧ RedPoly A (C v*f) F ∧ F ≠ 0 := by
  obtain ⟨v,B,hv,hb,i,hn⟩ := weighted_family A (fun _ : Unit => f) (fun _ => 1)
    (fun _ => Nat.one_pos) ⟨(),hf⟩
  exact ⟨_,_,hv,by simpa using hb i,hn⟩

/-- Gauss's lemma for the residue map. The primitive factor may lose
degree, as long as at least one of its coefficients remains nonzero. -/
theorem cancel (hf : RedPoly A f F) (hn : F ≠ 0) (hh : RedPoly A h H)
    (he : h = f*g) : ∃ G, RedPoly A g G ∧ H = F*G := by
  obtain ⟨d,e,P,Q,_,hd,hg,hq,hv⟩ := weighted_pair A (one_ne_zero : (1:K) ≠ 0) g 0
  rw [mul_one] at hd
  have hz := (hd.const.mul hh).eq (hf.mul hg) (by rw [he]; ring)
  have hen : e ≠ 0 := by
    intro hz'
    rw [hz',map_zero,zero_mul] at hz
    have hp := (mul_eq_zero.mp hz.symm).resolve_left hn
    have hQ : Q = 0 := by simpa using hq.eq (Red.zero A).const (by simp)
    exact hv.elim (fun t => t hz') (Or.rec (fun t => t hp) (fun t => t hQ))
  have ht := (hd.inv hen).const.mul hg
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (hd.ne hen),map_one,one_mul] at ht
  exact ⟨_,ht,hh.eq (hf.mul ht) he⟩

theorem dvd_of_ne (hf : RedPoly A f F) (hg : RedPoly A g G) (hn : F ≠ 0) (he : f ∣ g) :
    F ∣ G := by
  obtain ⟨p,hp⟩ := he
  obtain ⟨P,_,hP⟩ := hf.cancel hn hg hp
  exact ⟨P,hP⟩

theorem proportional (hf : RedPoly A f F) (hg : RedPoly A g G) (hn : F ≠ 0)
    (he : g = C v*f) : ∃ w, Red A v w ∧ G = C w*F := by
  obtain ⟨H,hH,hh⟩ := hf.cancel hn hg (he.trans (mul_comm ..))
  exact ⟨_,hH.of_const.1,hh.trans ((mul_comm ..).trans (congrArg (· * F) hH.of_const.2))⟩

end RedPoly

end J2.Good
