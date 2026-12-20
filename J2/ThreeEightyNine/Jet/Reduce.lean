module

public import J2.ThreeEightyNine.Jet.Integral
import J2.ThreeEightyNine.Jet.Impossible

/-! # Specialization at separated sites -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {a b c x y z : O} {L : O[X]} {u v w : K}
variable [CharP (ResidueField O) 1789]
  {W : (ResidueField O)[X]} {q : ResidueField O} {d e : K}

theorem reduce (hab : residue O a ≠ residue O b) (hbc : residue O b ≠ residue O c)
    (hca : residue O c ≠ residue O a) (hq : q ≠ 0)
    (hl : (L.map (residue O)).natDegree ≤ 9) (hw : W.natDegree ≤ 10)
    (hc : clockOp (cubic (residue O a) (residue O b) (residue O c))
        (L.map (residue O)) W = C q)
    (g : Packet (O.subtype a) (O.subtype b) (O.subtype c) 1 d e u v w (L.map O.subtype)) :
    False := by
  have hn (i : O) (hi : i = a ∨ i = b ∨ i = c) : residue O (L.eval i) ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval (residue O i)) hc
    rcases hi with rfl|rfl|rfl <;>
      simp [clockOp,cubic,eval_map_apply,he,hq.symm] at h
  have ha := hn a (by simp)
  have hb := hn b (by simp)
  have hd := hn c (by simp)
  have hj := nonzero_cube hab hca.symm ha
  obtain ⟨Y,rfl⟩ := weight_integral (B:=cubVal a b c 1 L)
    (nonzero_cube hbc hab.symm hb) (u:=d) (by rw [cubVal_map,map_one]; exact g.left)
  obtain ⟨Z,rfl⟩ := weight_integral (B:=cubVal a b c 1 L)
    (nonzero_cube hca hbc.symm hd) (u:=e) (by rw [cubVal_map,map_one]; exact g.right)
  obtain ⟨U,rfl⟩ := slope_integral (b:=b) (c:=c) (x:=1) (y:=Y) (z:=Z) (u:=u) ha
    (by rw [map_one]; exact g.atA)
  obtain ⟨V,rfl⟩ := slope_integral (b:=c) (c:=a) (x:=Y) (y:=Z) (z:=1) (u:=v) hb
    (by rw [map_one]; exact g.atB)
  obtain ⟨T,rfl⟩ := slope_integral (b:=a) (c:=b) (x:=Z) (y:=1) (z:=Y) (u:=w) hd
    (by rw [map_one]; exact g.atC)
  have hp : Packet a b c 1 Y Z U V T L :=
    packet_of_map (i:=O.subtype) (fun _ _ h => Subtype.ext h) (by rw [map_one]; exact g)
  have fy := weight_nonzero (x:=Y) (L:=L) (a:=b) (b:=c) (c:=a) (by rw [hp.left]; exact hj)
  have fz := weight_nonzero (x:=Z) (L:=L) (a:=c) (b:=a) (c:=b) (by rw [hp.right]; exact hj)
  exact Source.impossible ⟨hab,hbc,hca,by simp,fy,fz,hq,hl,hw,hc,hp.map (residue O)⟩

end J2.ThreeEightyNine.Jet
