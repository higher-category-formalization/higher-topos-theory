module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelCell
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegreeRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionMates
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarEvaluatedCell

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)

private theorem invert_scalar_pasting {C : Type*} [Category* C]
    {P Q R S T : C} {a : R ⟶ S} {b : S ⟶ R} {u : P ⟶ T} {v : T ⟶ S}
    {w : Q ⟶ R} {f : Q ⟶ P} {g : P ⟶ Q}
    [Mono a]
    (hi : b ≫ a = 𝟙 S) (hv : g ≫ f = 𝟙 P) (h : w ≫ a = f ≫ u ≫ v) :
    u ≫ v ≫ b = g ≫ w := by
  apply (cancel_mono a).1
  simp only [Category.assoc]
  rw [hi, Category.comp_id, h, ← Category.assoc g, hv, Category.id_comp]

private theorem markedScalarRestrictIso_composition_inv
    (W : MarkedSSet.{u}) (H : MarkedSimplicialPresheafDiagram D) :
    (markedScalarRestrictIso j W ((restrict i).obj H)).hom ≫
      (restrict j).map (markedScalarRestrictIso i W H).hom ≫
      (markedRestrictionCompositionIso i j).inv.app (markedScalarDiagram W H) =
    markedScalarMap W ((markedRestrictionCompositionIso i j).inv.app H) ≫
      (markedScalarRestrictIso (j ≫ i) W H).hom := by
  let e := markedRestrictionCompositionIso i j
  let u := (markedScalarRestrictIso j W ((restrict i).obj H)).hom
  let v := (restrict j).map (markedScalarRestrictIso i W H).hom
  let w := (markedScalarRestrictIso (j ≫ i) W H).hom
  let f := markedScalarMap W (e.hom.app H)
  let g := markedScalarMap W (e.inv.app H)
  let a := e.hom.app (markedScalarDiagram W H)
  let b := e.inv.app (markedScalarDiagram W H)
  have hi : b ≫ a = 𝟙 _ := (e.app (markedScalarDiagram W H)).inv_hom_id
  have h : w ≫ a = f ≫ u ≫ v := markedScalarRestrictIso_composition i W j H
  have hv : g ≫ f = 𝟙 _ := by
    rw [← markedScalarMap_comp]
    change markedScalarMap W (e.inv.app H ≫ e.hom.app H) = _
    rw [Iso.inv_hom_id_app, markedScalarMap_id]
  exact invert_scalar_pasting hi hv h

private theorem scalarExtend_mate_unit (W : MarkedSSet.{u}) (G : MarkedSimplicialPresheafDiagram B) :
    (extendAdjunction i).unit.app (markedScalarDiagram W G) ≫
      (restrict i).map ((markedScalarExtend i W).app G) =
    markedScalarMap W ((extendAdjunction i).unit.app G) ≫
      (markedScalarRestrictIso i W ((extend i).obj G)).hom := by
  change (extendAdjunction i).homEquiv _ _
    (((extendAdjunction i).homEquiv _ _).symm (scalarExtendMate i W G)) = _
  exact Equiv.apply_symm_apply _ _

variable (F : MarkedSimplicialPresheafDiagram D)

private theorem paste_fat_relabel_mates {C : Type*} [Category* C]
    {A B C' D E F G H I J : C}
    {v : A ⟶ B} {t : B ⟶ C'} {p : C' ⟶ D} {q : D ⟶ E} {r : E ⟶ F}
    {s : A ⟶ G} {u : G ⟶ H} {a : H ⟶ C'} {n : H ⟶ I} {b : I ⟶ D}
    {w : I ⟶ J} {k : J ⟶ F} {m : G ⟶ J}
    (h₀ : v ≫ t = s ≫ u ≫ a) (h₁ : a ≫ p = n ≫ b)
    (h₂ : b ≫ q ≫ r = w ≫ k) (h₃ : u ≫ n ≫ w = m) :
    (v ≫ t ≫ p ≫ q) ≫ r = s ≫ m ≫ k := by
  simp only [Category.assoc]
  rw [← Category.assoc v, h₀]
  simp only [Category.assoc]
  rw [← Category.assoc a, h₁]
  simp only [Category.assoc]
  rw [h₂, ← Category.assoc n, ← Category.assoc u, h₃]

private theorem move_fat_scalar_pasting {C E : Type*} [Category* C] [Category* E] (S : C ⥤ E)
    {P Q R T U V : C} {X Y Z : E}
    {v : X ⟶ S.obj P} {η : P ⟶ Q} {a : S.obj Q ⟶ Y} {b : Y ⟶ Z}
    {r : Q ⟶ R} {s : R ⟶ T} {t : P ⟶ U} {η' : U ⟶ R} {p : U ⟶ V} {q : V ⟶ T}
    {c : S.obj T ⟶ Z} (h₀ : a ≫ b = S.map (r ≫ s) ≫ c)
    (h₁ : η ≫ r = t ≫ η') (h₂ : η' ≫ s = p ≫ q) :
    (v ≫ S.map η ≫ a) ≫ b = (v ≫ S.map t ≫ S.map p ≫ S.map q) ≫ c := by
  simp only [Category.assoc]
  rw [h₀, ← Category.assoc (S.map η), ← S.map_comp, ← Category.assoc η, h₁,
    Category.assoc t, h₂, S.map_comp, S.map_comp, Category.assoc, Category.assoc]

private def relativeExtendedFatUnrestrictedCell (p q : SemiSimplexCategory) :
    fatBarCell ((restrict (j ≫ i)).obj F) p q ⟶
      (restrict j).obj (fatBarCell ((restrict i).obj F) p q) :=
  (markedFatBarCellMap ((markedRestrictionCompositionIso i j).hom.app F) (op q)).app p ≫
    fatBarRelabelCell j ((restrict i).obj F) p q

private def relativeExtendedFatScalarMiddle (p q : SemiSimplexCategory) :
    fatBarCell ((restrict (j ≫ i)).obj F) p q ⟶
      (restrict (j ≫ i)).obj (markedScalarDiagram (relativeFatWeight p.len)
        ((extend i).obj (fatBarDegree ((restrict i).obj F) q))) :=
  let W := relativeFatWeight.{u} p.len
  let H := (restrict i).obj F
  let Hq := fatBarDegree H q
  let Y := (extend i).obj Hq
  let S := restrict j
  let a := (extendAdjunction i).unit.app Hq
  let b := (markedScalarRestrictIso i W Y).hom
  let r := (markedRestrictionCompositionIso i j).inv.app (markedScalarDiagram W Y)
  relativeExtendedFatUnrestrictedCell i j F p q ≫ S.map (fatBarScalarCellIso H p q).hom ≫
    S.map (markedScalarMap W a) ≫ S.map b ≫ r

private theorem relativeExtendedFatScalarMatePasting_left (p q : SemiSimplexCategory) :
    relativeExtendedFatCellRelabelMate i j F p q ≫
        (restrict (j ≫ i)).map ((markedExtendedFatDiagramCellIso i F p q).hom) =
      relativeExtendedFatScalarMiddle i j F p q := by
  let a := extendAdjunction i
  let L := extend i
  let R := restrict i
  let S := restrict j
  let T := restrict (j ≫ i)
  let Q := markedRestrictionCompositionIso i j
  let W := relativeFatWeight.{u} p.len
  let H := R.obj F
  let Hq := fatBarDegree H q
  let Y := L.obj Hq
  let P := fatBarCell H p q
  let t : P ⟶ markedScalarDiagram W Hq := (fatBarScalarCellIso H p q).hom
  let v := relativeExtendedFatUnrestrictedCell i j F p q
  let k : L.obj (markedScalarDiagram W Hq) ⟶ markedScalarDiagram W Y :=
    (markedScalarExtend i W).app Hq
  have hP : t ≫ a.unit.app (markedScalarDiagram W Hq) = a.unit.app P ≫ R.map (L.map t) :=
    a.unit.naturality t
  have hQ : Q.inv.app (L.obj P) ≫ T.map (L.map t ≫ k) =
      S.map (R.map (L.map t ≫ k)) ≫ Q.inv.app (markedScalarDiagram W Y) :=
    (Q.inv.naturality (L.map t ≫ k)).symm
  let d := relativeExtendedFatCellRelabelMate i j F p q
  let z := (markedExtendedFatDiagramCellIso i F p q).hom
  have hz : z = L.map t ≫ k := markedExtendedFatDiagramCellIso_hom i F p q
  have hd : d = v ≫ S.map (a.unit.app P) ≫ Q.inv.app (L.obj P) :=
    (Category.assoc ((markedFatBarCellMap (Q.hom.app F) (op q)).app p)
      (fatBarRelabelCell j H p q) (S.map (a.unit.app P) ≫ Q.inv.app (L.obj P))).symm
  have hL : d ≫ T.map z =
      (v ≫ S.map (a.unit.app P) ≫ Q.inv.app (L.obj P)) ≫ T.map (L.map t ≫ k) :=
    (congrArg (fun y ↦ y ≫ T.map z) hd).trans (congrArg (fun y ↦
      (v ≫ S.map (a.unit.app P) ≫ Q.inv.app (L.obj P)) ≫ T.map y) hz)
  let a' := a.unit.app Hq
  let b' := (markedScalarRestrictIso i W Y).hom
  let r' := Q.inv.app (markedScalarDiagram W Y)
  have hv : Q.inv.app (L.obj P) ≫ T.map (L.map t ≫ k) =
      S.map (R.map (L.map t) ≫ R.map k) ≫ r' :=
    hQ.trans (congrArg (fun z ↦ S.map z ≫ r') (R.map_comp (L.map t) k))
  have ht : a.unit.app (markedScalarDiagram W Hq) ≫ R.map k = markedScalarMap W a' ≫ b' :=
    scalarExtend_mate_unit i W Hq
  have h : (v ≫ S.map (a.unit.app P) ≫ Q.inv.app (L.obj P)) ≫ T.map (L.map t ≫ k) =
      (v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b') ≫ r' :=
    move_fat_scalar_pasting S hv hP.symm ht
  have hAssoc : (v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b') ≫ r' =
      v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b' ≫ r' := by
    simp only [Category.assoc]
  exact hL.trans (h.trans hAssoc)

private theorem relativeExtendedFatScalarMatePasting_right (p q : SemiSimplexCategory) :
    relativeExtendedFatScalarMiddle i j F p q =
      (fatBarScalarCellIso ((restrict (j ≫ i)).obj F) p q).hom ≫
        markedScalarMap (relativeFatWeight p.len)
          ((extendAdjunction (j ≫ i)).homEquiv _ _
            ((markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌))) ≫
        (markedScalarRestrictIso (j ≫ i) (relativeFatWeight p.len)
          ((extend i).obj (fatBarDegree ((restrict i).obj F) q))).hom := by
  let e := extendAdjunction (j ≫ i)
  let a := extendAdjunction i
  let L := extend i
  let R := restrict i
  let S := restrict j
  let Q := markedRestrictionCompositionIso i j
  let W := relativeFatWeight.{u} p.len
  let G := (restrict (j ≫ i)).obj F
  let H := R.obj F
  let f := Q.hom.app F
  let Hq := fatBarDegree H q
  let Gq := fatBarDegree G q
  let Y := L.obj Hq
  let P := fatBarCell H p q
  let s : fatBarCell G p q ⟶ markedScalarDiagram W Gq := (fatBarScalarCellIso G p q).hom
  let t : P ⟶ markedScalarDiagram W Hq := (fatBarScalarCellIso H p q).hom
  let b₀ := (markedBarSimplicialTransport f).app (op ⦋q.len⦌)
  let b₁ := (markedBarSimplicialRelabel j H).app (op ⦋q.len⦌)
  let u := b₀ ≫ b₁
  let r := (markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌)
  let v := relativeExtendedFatUnrestrictedCell i j F p q
  have hk : v ≫ S.map t = s ≫ markedScalarMap W u ≫ (markedScalarRestrictIso j W Hq).hom :=
    (Category.assoc _ _ _).trans (fatBarScalarCell_relabel j f p q)
  have hm : (markedScalarRestrictIso j W Hq).hom ≫ S.map (markedScalarMap W (a.unit.app Hq)) =
      markedScalarMap W (S.map (a.unit.app Hq)) ≫ (markedScalarRestrictIso j W (R.obj Y)).hom :=
    (markedScalarRestrictIso_hom_natural j W Hq (a.unit.app Hq)).symm
  have hr₀ : e.homEquiv Gq Y r = b₀ ≫ b₁ ≫ S.map (a.unit.app Hq) ≫ Q.inv.app Y :=
    markedExtendedBarDegreeRelabel_mate i j F (op ⦋q.len⦌)
  have hr : e.homEquiv Gq Y r = u ≫ S.map (a.unit.app Hq) ≫ Q.inv.app Y :=
    hr₀.trans (Category.assoc b₀ b₁ _).symm
  let a' := a.unit.app Hq
  let b' := (markedScalarRestrictIso i W Y).hom
  let r' := Q.inv.app (markedScalarDiagram W Y)
  have hj : (markedScalarRestrictIso j W (R.obj Y)).hom ≫ S.map b' ≫ r' =
      markedScalarMap W (Q.inv.app Y) ≫ (markedScalarRestrictIso (j ≫ i) W Y).hom :=
    markedScalarRestrictIso_composition_inv i j W Y
  have hu : markedScalarMap W u ≫ markedScalarMap W (S.map a') ≫ markedScalarMap W (Q.inv.app Y) =
      markedScalarMap W (u ≫ S.map a' ≫ Q.inv.app Y) := by
    exact (congrArg (markedScalarMap W u ≫ ·) (markedScalarMap_comp W (S.map a') (Q.inv.app Y)).symm).trans
      (markedScalarMap_comp W u _).symm
  have h : (v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b') ≫ r' =
      s ≫ markedScalarMap W (u ≫ S.map a' ≫ Q.inv.app Y) ≫
        (markedScalarRestrictIso (j ≫ i) W Y).hom :=
    paste_fat_relabel_mates hk hm hj hu
  have hAssoc : relativeExtendedFatScalarMiddle i j F p q =
      (v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b') ≫ r' := by
    change v ≫ S.map t ≫ S.map (markedScalarMap W a') ≫ S.map b' ≫ r' = _
    simp only [Category.assoc]
  exact hAssoc.trans (h.trans (congrArg (fun z ↦
    s ≫ markedScalarMap W z ≫ (markedScalarRestrictIso (j ≫ i) W Y).hom) hr.symm))

private theorem relativeExtendedFatScalarMatePasting (p q : SemiSimplexCategory) :
    relativeExtendedFatCellRelabelMate i j F p q ≫
        (restrict (j ≫ i)).map ((markedExtendedFatDiagramCellIso i F p q).hom) =
      (fatBarScalarCellIso ((restrict (j ≫ i)).obj F) p q).hom ≫
        markedScalarMap (relativeFatWeight p.len)
          ((extendAdjunction (j ≫ i)).homEquiv _ _
            ((markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌))) ≫
        (markedScalarRestrictIso (j ≫ i) (relativeFatWeight p.len)
          ((extend i).obj (fatBarDegree ((restrict i).obj F) q))).hom := by
  exact (relativeExtendedFatScalarMatePasting_left i j F p q).trans
    (relativeExtendedFatScalarMatePasting_right i j F p q)

private theorem compare_extended_scalar_mates {C E : Type*} [Category* C] [Category* E]
    {L : C ⥤ E} {R : E ⥤ C} (a : L ⊣ R)
    {P Q : C} {U V : E} {d : P ⟶ R.obj U} {b : U ⟶ V} {e : P ⟶ Q} {g : L.obj Q ⟶ V}
    (h : d ≫ R.map b = e ≫ a.homEquiv Q V g) :
    (a.homEquiv P U).symm d ≫ b = L.map e ≫ g := by
  apply (a.homEquiv P V).injective
  rw [a.homEquiv_naturality_right, a.homEquiv_naturality_left, Equiv.apply_symm_apply]
  exact h

/-- The exact fat relabel after extension is the original marked
scalar map on the actual relabeled extended degree. -/
private theorem relativeExtendedFatDiagramCellRelabel_scalar (p q : SemiSimplexCategory) :
    relativeExtendedFatCellRelabel i j F p q ≫ (markedExtendedFatDiagramCellIso i F p q).hom =
      (markedExtendedFatDiagramCellIso (j ≫ i) F p q).hom ≫
        markedScalarMap (relativeFatWeight p.len) ((markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌)) := by
  let e := extendAdjunction (j ≫ i)
  let W := relativeFatWeight.{u} p.len
  let G := (restrict (j ≫ i)).obj F
  let U := fatBarDegree G q
  let Y := (extend i).obj (fatBarDegree ((restrict i).obj F) q)
  let s := (fatBarScalarCellIso G p q).hom
  let k := (markedScalarExtend (j ≫ i) W).app U
  let r := (markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌)
  let t := (markedExtendedFatDiagramCellIso i F p q).hom
  let d := relativeExtendedFatCellRelabelMate i j F p q
  have hR : e.homEquiv (markedScalarDiagram W U) (markedScalarDiagram W Y)
      (k ≫ markedScalarMap W r) =
      markedScalarMap W (e.homEquiv U Y r) ≫ (markedScalarRestrictIso (j ≫ i) W Y).hom :=
    markedScalarExtend_homEquiv (j ≫ i) W r
  have hL : d ≫ (restrict (j ≫ i)).map t =
      s ≫ markedScalarMap W (e.homEquiv U Y r) ≫ (markedScalarRestrictIso (j ≫ i) W Y).hom :=
    relativeExtendedFatScalarMatePasting i j F p q
  have h := compare_extended_scalar_mates e (hL.trans (congrArg (s ≫ ·) hR.symm))
  rw [markedExtendedFatDiagramCellIso_hom (j ≫ i) F p q, Category.assoc]
  exact h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
