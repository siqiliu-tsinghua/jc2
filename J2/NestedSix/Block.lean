module

public import J2.NestedSix.Triples
public import J2.Small360.Basis

/-! # Local moments separated by linear tests at either tenfold point -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}

variable [CharZero K] [IsAlgClosed K] {G : Plane K} {α β : K} {p : K[X]}

open Small360

theorem selected (h : Chart P Q 2 3 20 5 10) (t : Tie P Q 2 3 10 1 1)
    (c : Cut 2 3 20 5 10 1 1 10 4) (sp : Split P Q H 2 3 10 1 1)
    (hz : (col H).rootMultiplicity z = 6)
    (hl : ∀ w : K, w ≠ z → (col H).rootMultiplicity w ≤ 2) (hi : i ≤ 13)
    (hw : AtIndex (focus 1 1 20 P) (G*focus 1 1 30 Q) 20 256 i v) :
    Value (center z (focus 1 1 20 P)) (center z (G*focus 1 1 30 Q)) 12 256 i v := by
  obtain ⟨B,R,hr,he⟩ := hw
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := sp.normalized t
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hu := (GD.unit_order (sp.col_ne t.bp) z).trans hz
  rw [← he]
  apply hr.select_power (show (border B).rootMultiplicity z = 12 by
    rw [hb,order_pow hm.ne_zero,hu]) (by decide) (by decide) (i := i) (by omega : i+2*20 < 256)
    ((h.focus_source t c).multiple G)
  intro w hw hh
  have := hl w hw
  rw [hb,order_pow hm.ne_zero,GD.unit_order (sp.col_ne t.bp)] at hh ⊢
  constructor
  · omega
  interval_cases i <;> omega

def Local (P Q : Plane K) (z : K) (p : K[X]) : Prop :=
  ∀ {G : Plane K} {j i : ℕ} {v : K}, j ≤ 4 → i ≤ 26 → Depth z p j G →
    Value (center z P) (center z (G*Q)) 20 512 i v →
      (i < 24+j ∨ 2 ≤ j → v = 0) ∧ (i = 25 → j = 1 → v ≠ 0)

theorem Model.block (h : Model P Q R f J a) (hz : f.rootMultiplicity z = 10) :
    ∃ p : K[X], p.eval 0 = z ∧ Local P Q z p := by
  have hc := h.toData.toFace.chart hz (by decide)
  obtain ⟨H,u,t,c,s,hu,hl⟩ := h.split hz
  have hF : Carry (center z P) (center z Q) (center z P) (center z Q) 0 (along 0) := by
    intro G m N i v _ h
    simpa using h
  obtain ⟨p,hp,he⟩ := line_end t.ap (.inl rfl : 1 = 1 ∨ 1 = 2)
    (w := u) (by omega) z 0 0
  refine ⟨p,hp,?_⟩
  intro G j i v hj hi hd hw
  by_cases him : i ≤ 24+j
  · obtain ⟨W,hW,x,hx,hb⟩ := hd.travel t.ap t.bp he
    rcases lt_or_ge i (11+j) with hk|hk
    · have hn := hF.early hw (by decide) t.ap t.bp t.first t.second
        (d := 1*j) ⟨_,hW⟩ (by omega) (by omega)
      exact ⟨fun _ => hn,by omega⟩
    obtain ⟨l,hk⟩ := Nat.exists_eq_add_of_le hk
    have hy : AtIndex (focus 1 1 20 (center z P))
        ((y K-MvPolynomial.C u)^j*W*focus 1 1 30 (center z Q)) 20 256 l v :=
      hF.descend hw (by decide) t.ap t.bp t.first t.second hW (by omega) (by omega)
    have hv := selected hc t c s hu hl (by omega) hy
    have hu' : center u (y K-MvPolynomial.C u) = y K := by simp [center]
    rw [map_mul,map_mul,map_pow,hu'] at hv
    have he' : border (center u W) = C x := by rw [border_center,hb,C_comp]
    have hh := read_six (hc.child t c s u hu (by decide)) hx he' hj (by omega) hv
    exact ⟨fun h => hh.1 (by omega),fun h h' => hh.2 (by omega) h'⟩
  exact ⟨by omega,by omega⟩

end J2.NestedSix
