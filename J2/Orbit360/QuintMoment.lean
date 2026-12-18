module

public import J2.Orbit360.TripleMoment
public import J2.TwoTen.Ten.Angle

/-! # The quadratic shift of a quintuple point on the 7/3 angle -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



namespace Quint
/-- Separate the first two integral shifts before choosing a multiplier. -/
theorem swap_carry (path : Shifts r s c k P Q U V) :
    ∃ α β T, Carry Q (P^2) V (U^2) α (MvPolynomial.C β+x K*T) := by
  induction path with
  | refl =>
    refine ⟨0,0,0,?_⟩
    intro G m N i v _ h
    simpa using h
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,β,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨u,v,L,he⟩ : ∃ u v L,
        shiftY a z+MvPolynomial.C α*x K+x K^2*(MvPolynomial.C β+x K*S) = y K+MvPolynomial.C u*x K+x K^2*(MvPolynomial.C v+x K*L) := by
      have ha := t.ap
      by_cases h₁ : a = 1
      · exact ⟨z+α,β,S,by rw [shiftY,h₁,pow_one,map_add]; ring⟩
      by_cases h₂ : a = 2
      · exact ⟨α,z+β,S,by rw [shiftY,h₂,map_add]; ring⟩
      exact ⟨α,β,S+MvPolynomial.C z*x K^(a-3),by
        rw [shiftY,show x K^a = x K^(a-3)*x K^3 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
        ring⟩
    refine ⟨u,v,L,?_⟩
    intro G m N i w hm hv
    have hw := (h hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,map_pow,subst_x,map_add,subst_C,map_mul,subst_x,he] at hw
    simpa only [map_pow] using hw


structure Point (P Q : Plane K) (z α β : K) : Prop where
  see : ∀ {G : Plane K} {v σ : K} {i d : ℕ}, 3*i = 42+d → d ≤ 12 →
    (∀ S : Plane K, ∃ W, test 7 3 z α (MvPolynomial.C β+x K^3*S) G =
      x K^d*W ∧ border W = C σ) →
    Value (center z Q) (center z (G*P^2)) 25 512 i v → (v = 0 ↔ σ = 0)
  quiet : ∀ {G : Plane K} {v : K},
    (∀ S : Plane K, x K^14 ∣ test 7 3 z α (MvPolynomial.C β+x K^3*S) G) →
    Value (center z Q) (center z (G*P^2)) 25 512 18 v → v = 0

variable [CharZero K] [IsAlgClosed K]

theorem point (h : Face 3 5 12 5 12 P Q f J) (hz : f.rootMultiplicity z = 5) :
    ∃ α β, Point P Q z α β := by
  obtain ⟨g,hg,hg'⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨U,V,path,g',t⟩ := (h.chart hz (by decide)).forced (a := 7) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  have he := t.endForm g' path h.first h.second (h.centered z) hg (d := 1)
    (by decide) (by decide) (by decide)
  obtain ⟨α,β,S,hw⟩ := swap_carry path
  rw [← map_pow] at hw
  have hs : zoom 7 3 (MvPolynomial.C β+x K*S) =
      MvPolynomial.C β+x K^3*zoom 7 3 S := by simp [zoom]
  refine ⟨α,β,?_,?_⟩
  · intro G v σ i d hi hd hh hv
    obtain ⟨W,hW,hW'⟩ := hh (zoom 7 3 S)
    rw [← hs] at hW
    obtain ⟨R,hR,hR',hdv⟩ := hw.leading hv (by decide) t.ap t.bp t.second
      (t.first.inward_power 2) hW (by omega) (by omega) he.db
    rw [t.first.initial_power,hW'] at hdv
    refine ⟨?_,DoubleSix.mute he.db (by decide) hR hR' hdv⟩
    intro hv'
    rw [hv',zero_mul] at hR'
    by_contra hn
    obtain ⟨T,hT,hT',ht⟩ := DoubleSix.divide hR hR' hdv hn
    exact TwoTen.Ten.Angle.pole he hg' (by simp [h.jn]) hT hT' ht
  intro G v hh hv
  exact hw.early hv (by decide) t.ap t.bp t.second (t.first.inward_power 2)
    (d := 14) (by rw [hs]; exact hh _) (by decide) (by decide)

end Quint

end J2.Orbit360
