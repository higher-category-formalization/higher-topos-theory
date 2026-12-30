module

import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIso
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.YonedaPointClasses

section
/-!
HTT Remark 6.3.5.26, p. 630. The representable test in the converse uses two
Yoneda comparisons. Following Dharmavati213's RepresentableUnitIso, keep the
automorphism of V arising from the printed comparison. Its image under the
slice functor is invertible and accounts for the choice of the point.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.SiteSheaves (uliftEdge yonedaEdge)
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.UniversalToposSheafMorphisms

-- The edge with the evaluation object fixed and the representing object moving.
private def moving26 {A B : SSet.{v}} (a : A _⦋0⦌) {b c : B _⦋0⦌} (e : B.Edge b c) :
    ((SSet.uliftFunctor.{v+1,v}).obj (A ⊗ B)).Edge (ULift.up (a,b)) (ULift.up (a,c)) :=
  let d := SSet.Edge.id (X := A) a
  let p : (A ⊗ B).Edge (a,b) (a,c) := SSet.Edge.mk (X := A ⊗ B) (d.edge,e.edge)
    (Prod.ext d.src_eq e.src_eq) (Prod.ext d.tgt_eq e.tgt_eq)
  uliftEdge p

private theorem post26 {A : SSet.{u+2}} [A.Quasicategory] (w : A _⦋0⦌)
    {x y : A _⦋0⦌} (e : A.Edge x y) (a : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x) :
    spacesπ₀.map (homMk ((moving26 (SSet.opObjEquiv.symm w) e).map
      (mappingSpaceDiagram (fst A.op A) (snd A.op A))))
      (mapDiagPi0Equiv w x (hoEquivRS A w x a)) =
    mapDiagPi0Equiv w y (hoEquivRS A w y (a ≫ homMk e)) := by
  let E := (moving26 (SSet.opObjEquiv.symm w) e).map
    (mappingSpaceDiagram (fst A.op A) (snd A.op A))
  have he : E.edge = (spacesEdgeOfHom (presheaves.kanValueMap (yonedaEdge e) w)).edge := by
    rw [presheaves.spacesEdgeOfHom_kanValueMap]
    change _ = (printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex w)
      spaces.{u+2}).app (op ⦋1⦌) (ULift.up e.edge)
    rw [comp_evalAtVertex, printedYonedaEmbedding, uncurry_curry,
      printedYonedaMap_eq_mappingSpaceDiagram]
    change _ = (mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋1⦌)
      ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+3,u+2} A.op A).app (op ⦋1⦌)
        ((SSet.const (printedYonedaEvaluationVertex w) : (SSet.uliftFunctor.{u+3,u+2}.obj A) ⟶ _).app
          (op ⦋1⦌) (ULift.up e.edge), ULift.up e.edge))
    rw [presheaves.const_app_eq_σ, liftedProduct_apply]
    rfl
  have hs (z : A _⦋0⦌) : presheaves.kanValue (printedYonedaVertex z) w =
      spaces.vertexEquiv ((mappingSpaceDiagram (fst A.op A) (snd A.op A)).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm w,z))) := by
    rw [mappingSpaceDiagram_app_vertex, spaces.vertexEquiv_ofKan, presheaves.kanValue_yoneda]
  have h := presheaves.mapπ₀_spacesHom_of_edge_eq E _ he (hs x) (hs y)
    (presheaves.yonedaClass (yonedaHomEquiv A w x a))
  obtain ⟨k,rfl⟩ : ∃ k : A.Edge w x, homMk k = a := exists_edge_of_homotopyCategory_hom a
  rw [spacesπ₀_map_homMk]
  dsimp only [mapDiagPi0Equiv, hoEquivRS, Equiv.trans_apply, Equiv.cast_apply,
    Equiv.ofBijective_apply]
  have hc := yonedaHomEquiv_comp A k (homMk e)
  rw [yonedaHomEquiv_homMk A e, ← yonedaHomEquiv_homMk A k] at hc
  rw [hc, presheaves.yonedaClass_comp]
  simp only [cast_cast]
  exact h

private theorem moveValue26 {Z : SSet.{u+1}} {K : SSet.{u+2}}
    (Φ : K ⟶ (largeSheaves.{u} Z : SSet.{u+2})) (w : Z _⦋0⦌)
    {x y : K _⦋0⦌} (e : K.Edge x y)
    (t : π₀ (presheaves.kanValue (Φ.app (op ⦋0⦌) x).1 w).obj) :
    spacesπ₀.map (homMk ((moving26 (A := ((SSet.uliftFunctor.{u+2,u+1}).obj Z).op)
      (SSet.opObjEquiv.symm (ULift.up w)) e).map (twoVarUncurry Φ)))
      (twoVarPi0Equiv Φ w x t) =
    twoVarPi0Equiv Φ w y
      (mapπ₀ (presheaves.kanValueMap ((e.map Φ).map (largeSheaves.{u} Z).ι) w).hom t) := by
  let E := (moving26 (A := ((SSet.uliftFunctor.{u+2,u+1}).obj Z).op)
    (SSet.opObjEquiv.symm (ULift.up w)) e).map (twoVarUncurry Φ)
  let r := presheaves.kanValueMap ((e.map Φ).map (largeSheaves.{u} Z).ι) w
  have he : E.edge = spacesValueUniverseLift.{u+1}.app (op ⦋1⦌)
      (ULift.up (spacesEdgeOfHom r).edge) := by
    dsimp only [r]
    rw [presheaves.spacesEdgeOfHom_kanValueMap]
    let p := (e.map Φ).map (largeSheaves.{u} Z).ι
    change spacesValueUniverseLift.{u+1}.app (op ⦋1⦌) (ULift.up
      (((ihom.ev _).app spaces.{u+1}).app (op ⦋1⦌)
        (((SSet.uliftFunctor.{u+2,u+1}).obj Z.op).σ 0 (printedYonedaEvaluationVertex w), p.edge))) = _
    rw [← presheaves.const_app_eq_σ (K := printedPresheaves Z) _ p.edge]
    rfl
  let E' := E.ofEq (twoVarUncurry_app_vertex Φ w x) (twoVarUncurry_app_vertex Φ w y)
  have h := kanLiftPi0Equiv_naturality r E' he t
  have hc := presheaves.mapπ₀_spacesHom_of_edge_eq E (spacesHom E')
    (presheaves.spacesEdgeOfHom_spacesHom_edge E').symm
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex Φ w x).symm)
    (congrArg spaces.vertexEquiv (twoVarUncurry_app_vertex Φ w y).symm)
    (kanLiftPi0Equiv _ t)
  rw [spacesπ₀_map_homMk]
  dsimp only [twoVarPi0Equiv, Equiv.trans_apply, Equiv.cast_apply]
  exact hc.trans (congrArg (cast _) h)

private theorem moveCast26 {a b c d : spaces.{u+2} _⦋0⦌} (e : spaces.Edge a b)
    (k : spaces.Edge c d) (h : e.edge = k.edge) (ha : a = c) (hb : b = d)
    (s : spacesπ₀.obj (HomotopyCategory.mk a)) :
    spacesπ₀.map (homMk k) (cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) ha) s) =
    cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) hb)
      (spacesπ₀.map (homMk e) s) := by
  subst c d
  obtain rfl : e = k := Edge.ext h
  rfl

private theorem movingMap26 {A B C : SSet.{v}} (F : A ⟶ B) (a : A _⦋0⦌)
    {x y : C _⦋0⦌} (e : C.Edge x y) :
    ((moving26 a e).map ((SSet.uliftFunctor.{v+1,v}).map (F ⊗ₘ 𝟙 C))).edge =
    (moving26 (F.app (op ⦋0⦌) a) e).edge := by
  change ULift.up (F.app (op ⦋1⦌) (A.σ 0 a), e.edge) =
    ULift.up (B.σ 0 (F.app (op ⦋0⦌) a), e.edge)
  rw [show F.app (op ⦋1⦌) (A.σ 0 a) = B.σ 0 (F.app (op ⦋0⦌) a) from
    NatTrans.naturality_apply F (SimplexCategory.σ (0 : Fin 1)).op a]

set_option quotPrecheck false
private abbrev Lpt := (LTop.{u} : SSet.{u+2})
private abbrev U₃pt := SSet.uliftFunctor.{u+3,u+2}
private abbrev Jpt : Lpt.{u} ⟶ Lpt.{u}.op.op := (SSet.opFunctorCompOpFunctorIso.app Lpt.{u}).inv
private abbrev D₀pt := mappingSpaceDiagram (fst Lpt.{u} Lpt.{u}.op ≫ Jpt.{u}) (snd Lpt.{u} Lpt.{u}.op)
private abbrev D₁pt := mappingSpaceDiagram (fst Lpt.{u}.op.op Lpt.{u}.op) (snd Lpt.{u}.op.op Lpt.{u}.op)
private abbrev S₀pt := (fun z : spaces.{u+2} _⦋0⦌ ↦ spacesπ₀.obj (HomotopyCategory.mk z))

local instance lop26 : Lpt.{u}.op.Quasicategory := quasicategory_op

private theorem diagEq26 : U₃pt.{u}.map (Jpt.{u} ⊗ₘ 𝟙 Lpt.{u}.op) ≫ D₁pt.{u} = D₀pt.{u} := by
  erw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd, Category.comp_id]

private def diag26 (b : Lpt.{u} _⦋0⦌) (x : Lpt.{u}.op _⦋0⦌) :
    (HomotopyCategory.mk (SSet.opObjEquiv.symm b) ⟶ HomotopyCategory.mk x) ≃
      S₀pt.{u} (D₀pt.{u}.app (op ⦋0⦌) (ULift.up (b,x))) :=
  (hoEquivRS Lpt.{u}.op _ x).trans ((mapDiagPi0Equiv _ x).trans
    (Equiv.cast (congrArg S₀pt.{u} (app_eq_of_comp_eq diagEq26
      (x := ULift.up (b,x)) (y := ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm b),x))
      rfl))))

private theorem diagNat26 (b : Lpt.{u} _⦋0⦌) {x y : Lpt.{u}.op _⦋0⦌} (e : Lpt.{u}.op.Edge x y)
    (a : HomotopyCategory.mk (SSet.opObjEquiv.symm b) ⟶ HomotopyCategory.mk x) :
    spacesπ₀.map (homMk ((moving26 b e).map D₀pt.{u})) (diag26 b x a) =
      diag26 b y (a ≫ homMk e) := by
  have he : ((moving26 (Jpt.{u}.app (op ⦋0⦌) b) e).map D₁pt.{u}).edge =
      ((moving26 b e).map D₀pt.{u}).edge := by
    rw [← diagEq26, Edge.map_edge, ← movingMap26 Jpt.{u} b e]
    rfl
  dsimp only [diag26, Equiv.trans_apply, Equiv.cast_apply]
  rw [← post26]
  exact moveCast26 _ _ he (app_eq_of_comp_eq diagEq26 (x := ULift.up (b,x)) rfl)
    (app_eq_of_comp_eq diagEq26 (x := ULift.up (b,y)) rfl) _

variable {P : SSet.{u+1}} [P.Quasicategory] (hP : IsInfinityTopos.{u,u+1} P) (V : P _⦋0⦌)
private abbrev res26 := lTopYoneda ≫ lTopSheafRestriction hP
private abbrev base26 := (etaleSliceFunctor hP).app (op ⦋0⦌)
  (SSet.opObjEquiv.symm (ULift.up V))
private abbrev j26 := (smallToLargeSheaves.{u} P).app (op ⦋0⦌) (ULift.up V)
private abbrev pt26 (x : Lpt.{u}.op _⦋0⦌) :
    (U₃pt.{u}.obj (Lpt.{u} ⊗ Lpt.{u}.op)) _⦋0⦌ := ULift.up (base26 hP V,x)

omit [P.Quasicategory] in
private theorem resEq26 :
    U₃pt.{u}.map (etaleSliceFunctor hP ⊗ₘ 𝟙 Lpt.{u}.op) ≫ lTopYonedaTwoVar =
      twoVarUncurry (res26 hP) := by
  simpa only [Category.id_comp] using
    (twoVarUncurry_comp_lTopSheafRestriction hP (𝟙 Lpt.{u}.op)).symm

omit [P.Quasicategory] in
private theorem resApp26 (x : Lpt.{u}.op _⦋0⦌) :
    (twoVarUncurry (res26 hP)).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up V),x)) =
    lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V x) :=
  (app_eq_of_comp_eq (resEq26 hP) rfl).symm

private def class26 (z : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌) :
    (HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk z) ≃
      π₀ (presheaves.kanValue z.1 V).obj :=
  (largeSheafHomEquiv (j26 V) z).trans
    ((eqToIso (congrArg (HomotopyCategory.mk (X := printedPresheaves P))
      (smallToLargeSheaves_app_val V))).homFromEquiv.trans
      (Equiv.ofBijective _ (presheaves.bijective_yonedaClass V z.1)))

private theorem classNat26 {z z' : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌}
    (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk z)
    (e : (largeSheaves.{u} P : SSet.{u+2}).Edge z z') :
    class26 V z' (g ≫ homMk e) =
      mapπ₀ (presheaves.kanValueMap (e.map (largeSheaves.{u} P).ι) V).hom (class26 V z g) := by
  have : (printedPresheaves P).Quasicategory := functorSimplicialSet_quasicategory _ _
  dsimp only [class26, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homFromEquiv, Equiv.coe_fn_mk]
  rw [largeSheafHomEquiv_apply, largeSheafHomEquiv_apply, Functor.map_comp,
    ← presheaves.yonedaClass_comp, ← eqToHom_mapHo_homMk_eqToHom (largeSheaves.{u} P).ι e]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

private def liftClass26 (x : Lpt.{u}.op _⦋0⦌) :=
  (class26 V ((res26 hP).app (op ⦋0⦌) x)).trans
    ((twoVarPi0Equiv (res26 hP) V x).trans
      (Equiv.cast (congrArg S₀pt.{u} (resApp26 hP V x))))

private theorem liftNat26 {x y : Lpt.{u}.op _⦋0⦌} (e : Lpt.{u}.op.Edge x y)
    (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk ((res26 hP).app (op ⦋0⦌) x)) :
    spacesπ₀.map (homMk ((moving26 (base26 hP V) e).map lTopYonedaTwoVar))
      (liftClass26 hP V x g) = liftClass26 hP V y (g ≫ homMk (e.map (res26 hP))) := by
  let a : ((SSet.uliftFunctor.{u+2,u+1}).obj P).op _⦋0⦌ :=
    SSet.opObjEquiv.symm (ULift.up V)
  have he : ((moving26 a e).map (twoVarUncurry (res26 hP))).edge =
      ((moving26 (base26 hP V) e).map lTopYonedaTwoVar).edge := by
    rw [← resEq26, Edge.map_edge, Edge.map_edge]
    exact congrArg (lTopYonedaTwoVar.app (op ⦋1⦌)) (movingMap26 (etaleSliceFunctor hP) a e)
  dsimp only [liftClass26, Equiv.trans_apply, Equiv.cast_apply]
  rw [classNat26, ← moveValue26]
  exact moveCast26 _ _ he (resApp26 hP V x) (resApp26 hP V y) _

/-- Large Yoneda for a representable restricted along the slice functor. -/
private def chartEquiv26 (x : Lpt.{u}.op _⦋0⦌) :=
  (liftClass26 hP V x).trans
    ((evalNatTransPi0Iso lTopYonedaLiftIso (pt26 hP V x)).toEquiv.trans
      (diag26 (base26 hP V) x).symm)

private theorem chartNat26 {x y : Lpt.{u}.op _⦋0⦌} (e : Lpt.{u}.op.Edge x y)
    (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk ((res26 hP).app (op ⦋0⦌) x)) :
    chartEquiv26 hP V y (g ≫ homMk (e.map (res26 hP))) =
      chartEquiv26 hP V x g ≫ homMk e := by
  apply (diag26 (base26 hP V) y).injective
  rw [← diagNat26]
  dsimp only [chartEquiv26, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    evalNatTransPi0Iso_toEquiv_apply, evalNatTransPi0Iso_toEquiv_apply]
  exact spacesπ₀_evalNatTrans_naturality_generic lTopYonedaLiftIso.hom
    (moving26 (base26 hP V) e) _ _ _ _ (liftNat26 hP V e g) rfl rfl

private theorem classId26 :
    class26 V (j26 V) (𝟙 _) =
      cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
        (kanValue_smallToLargeSheaves V V).symm) (hoEquivRS P V V (𝟙 _)) := by
  have : (printedPresheaves P).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [yonedaPoint_eq_hoEquivRS_id]
  dsimp only [class26, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homFromEquiv, Equiv.coe_fn_mk]
  rw [largeSheafHomEquiv_apply, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl]
  erw [Category.comp_id]
  suffices ∀ (z : (printedPresheaves P) _⦋0⦌) (h : z = printedYonedaVertex V),
      presheaves.yonedaClass (eqToIso (congrArg (HomotopyCategory.mk (X := printedPresheaves P)) h)).inv =
        cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
          (congrArg (fun F ↦ presheaves.kanValue F V) h.symm)) (presheaves.yonedaPoint V) from
    this _ (smallToLargeSheaves_app_val V)
  intro z h
  subst z
  rw [eqToIso_refl, Iso.refl_inv, presheaves.yonedaClass, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom (presheaves.valueIso _ V).inv_hom_id _

omit [P.Quasicategory] in
private theorem sliceApp26 :
    lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))) =
    (twoVarUncurry (etaleSliceOpFunctor hP ≫ lTopYoneda ≫ lTopSheafRestriction hP)).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)) :=
  app_eq_of_comp_eq (twoVarUncurry_comp_lTopSheafRestriction hP
    (etaleSliceOpFunctor hP)).symm rfl

private theorem evalClass26
    (F : (SSet.uliftFunctor.{u+2,u+1}).obj P ⟶ (largeSheaves.{u} P : SSet.{u+2}))
    (τ : functorHomotopyObj (smallToLargeSheaves.{u} P) ⟶ functorHomotopyObj F) :
    twoVarPi0Equiv F V (ULift.up V)
      (class26 V (F.app (op ⦋0⦌) (ULift.up V)) (evalNatTrans τ (ULift.up V))) =
    spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u+2,u+1}).obj P) P).map τ ≫
      eqToHom (twoVarHoFunctor_obj F)) (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
        (class26 V (j26 V) (𝟙 _))) := by
  let z := F.app (op ⦋0⦌) (ULift.up V)
  obtain ⟨e,he⟩ : ∃ e : (largeSheaves.{u} P : SSet.{u+2}).Edge (j26 V) z,
      homMk e = evalNatTrans τ (ULift.up V) :=
    exists_edge_of_homotopyCategory_hom (evalNatTrans τ (ULift.up V))
  refine Eq.trans ?_ (twoVarHoFunctor_evalNatTrans_pi0 τ
    (ULift.up V) V e he _).symm
  have hc := classNat26 V (𝟙 _) e
  rw [Category.id_comp, he] at hc
  rw [← hc]

private theorem classCast26 {z z' : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌}
    (h : z = z') (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk z)
    (g' : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk z') (hg : HEq g g') :
    cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
      (congrArg (fun z : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌ ↦ presheaves.kanValue z.1 V) h))
      (class26 V _ g) = class26 V _ g' := by
  subst z'
  cases eq_of_heq hg
  rfl

private theorem reindex26 {K : SSet.{u+2}} (F : K ⟶ (largeSheaves.{u} P : SSet.{u+2}))
    (k : K _⦋0⦌) (x : Lpt.{u}.op _⦋0⦌)
    (h : (res26 hP).app (op ⦋0⦌) x = F.app (op ⦋0⦌) k)
    (H : lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V x) =
      (twoVarUncurry F).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up V),k)))
    (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk ((res26 hP).app (op ⦋0⦌) x))
    (g' : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌) k)) (hg : HEq g g') :
    cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) H) (liftClass26 hP V x g) =
      twoVarPi0Equiv F V k (class26 V _ g') := by
  rw [← classCast26 V h g g' hg]
  dsimp only [liftClass26, Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_cast]
  exact twoVarPi0Equiv_eq_of_val_eq (res26 hP) V x F V k
    (congrArg (fun z : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌ ↦ presheaves.kanValue z.1 V) h)
    ((resApp26 hP V x).trans H) _

private theorem liftTaut26
    (ψ : (SSet.uliftFunctor.{u+2,u+1}).obj P ⟶ Lpt.{u}.op)
    (τ : functorHomotopyObj (smallToLargeSheaves.{u} P) ⟶
      functorHomotopyObj (ψ ≫ lTopYoneda ≫ lTopSheafRestriction hP))
    (H : lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V (ψ.app (op ⦋0⦌) (ULift.up V))) =
      (twoVarUncurry (ψ ≫ lTopYoneda ≫ lTopSheafRestriction hP)).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up V),ULift.up V))) :
    cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) H)
      (liftClass26 hP V (ψ.app (op ⦋0⦌) (ULift.up V)) (evalNatTrans τ (ULift.up V))) =
    spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
      (twoVarHoFunctor ((SSet.uliftFunctor.{u+2,u+1}).obj P) P).map τ ≫
      eqToHom (twoVarHoFunctor_obj (ψ ≫ lTopYoneda ≫ lTopSheafRestriction hP))) (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
        (class26 V (j26 V) (𝟙 _))) := by
  refine Eq.trans ?_ (evalClass26 V _ τ)
  exact reindex26 hP V (ψ ≫ lTopYoneda ≫ lTopSheafRestriction hP) (ULift.up V)
    (ψ.app (op ⦋0⦌) (ULift.up V)) rfl H
    (evalNatTrans τ (ULift.up V)) (evalNatTrans τ (ULift.up V)) HEq.rfl

private local instance upInst26 : ((SSet.uliftFunctor.{u+2,u+1}).obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance

omit [P.Quasicategory] in
private theorem actEq26 :
    U₃pt.{u}.map (etaleSliceFunctor hP ⊗ₘ etaleSliceOpFunctor hP) ≫ D₀pt.{u} = mappingSpaceDiagram (fst ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫ SSet.opFunctor.map (etaleSliceOpFunctor hP))
    (snd ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫ etaleSliceOpFunctor hP) := by
  unfold D₀pt
  rw [map_mappingSpaceDiagram, tensorHom_fst_assoc, opFunctor_map_etaleSliceOpFunctor,
    tensorHom_snd]

omit [P.Quasicategory] in
private theorem actApp26 :
    D₀pt.{u}.app (op ⦋0⦌) (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))) =
      (mappingSpaceDiagram (fst ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫ SSet.opFunctor.map (etaleSliceOpFunctor hP))
    (snd ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫ etaleSliceOpFunctor hP)).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)) :=
  app_eq_of_comp_eq (actEq26 hP) rfl

private theorem actPoint26 (a : HomotopyCategory.mk V ≅ HomotopyCategory.mk V) :
    spacesπ₀.map (evalNatTrans (natTransHom (twoVarActionHomotopy (etaleSliceOpFunctor hP)))
      (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V))) (mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V)
        (hoEquivRS ((SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V) (hoULiftHomEquiv P V V a.hom))) =
    cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) (actApp26 hP V))
      (diag26 (base26 hP V) ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))
        ((mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom))) := by
  refine (actionHom_evalNatTrans_pi0 (etaleSliceOpFunctor hP) (ULift.up V) (ULift.up V)
    (hoULiftHomEquiv P V V a.hom)).trans ?_
  dsimp only [diag26, Equiv.trans_apply, Equiv.cast_apply]
  rw [cast_cast]
  rfl

-- Fix both the source and target diagrams in each universe explicitly.
private theorem triple26 (a : HomotopyCategory.mk V ≅ HomotopyCategory.mk V)
    (h1 : spacesπ₀.map (evalNatTrans (printedYonedaLiftIso P).hom
        (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)))
      (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
        (cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
          (kanValue_smallToLargeSheaves V V).symm) (hoEquivRS P V V (𝟙 _)))) =
        mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V)
          (hoEquivRS ((SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V) (hoULiftHomEquiv P V V a.hom)))
    (d : spacesπ₀.obj (HomotopyCategory.mk
      (lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))))))
    (hi : spacesπ₀.map (evalNatTrans lTopYonedaLiftIso.hom (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)))) d =
      diag26 (base26 hP V) ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))
        ((mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom))) :
      spacesπ₀.map (evalNatTrans ((printedYonedaLiftIso P).hom ≫
        natTransHom (twoVarActionHomotopy (etaleSliceOpFunctor hP)) ≫
        natTransWhiskerLeft
          ((SSet.uliftFunctor.{u+3,u+2}).map (etaleSliceFunctor hP ⊗ₘ etaleSliceOpFunctor hP))
          (actEq26 hP)
          (twoVarUncurry_comp_lTopSheafRestriction hP (etaleSliceOpFunctor hP)).symm
          lTopYonedaLiftIso.inv)
        (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)))
        (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
          (cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
            (kanValue_smallToLargeSheaves V V).symm) (hoEquivRS P V V (𝟙 _)))) =
      cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) (sliceApp26 hP V)) d := by
  exact spacesπ₀_evalNatTrans_triple_whisker_inv
    (F₁ := twoVarUncurry (smallToLargeSheaves.{u} P))
    (F₂ := mappingSpaceDiagram
      (fst ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P))
      (snd ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P)))
    (G₁ := D₀pt.{u}) (G₂ := lTopYonedaTwoVar.{u})
    (F₃ := mappingSpaceDiagram
      (fst ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫
        SSet.opFunctor.map (etaleSliceOpFunctor hP))
      (snd ((SSet.uliftFunctor.{u+2,u+1}).obj P).op ((SSet.uliftFunctor.{u+2,u+1}).obj P) ≫
        etaleSliceOpFunctor hP))
    (F₄ := twoVarUncurry (etaleSliceOpFunctor hP ≫ lTopYoneda ≫ lTopSheafRestriction hP))
    ((SSet.uliftFunctor.{u+3,u+2}).map (etaleSliceFunctor hP ⊗ₘ etaleSliceOpFunctor hP))
    (actEq26 hP) (twoVarUncurry_comp_lTopSheafRestriction hP (etaleSliceOpFunctor hP)).symm
    (printedYonedaLiftIso P).hom (natTransHom (twoVarActionHomotopy (etaleSliceOpFunctor hP)))
    lTopYonedaLiftIso (pt := ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)) (ptQ := pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))) rfl (actApp26 hP V) (sliceApp26 hP V)
    (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
      (cast (congrArg (fun K : KanCat.{u+1} ↦ π₀ K.obj)
        (kanValue_smallToLargeSheaves V V).symm) (hoEquivRS P V V (𝟙 _))))
    (mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V)
      (hoEquivRS ((SSet.uliftFunctor.{u+2,u+1}).obj P) (ULift.up V) (ULift.up V)
        (hoULiftHomEquiv P V V a.hom)))
    (diag26 (base26 hP V) ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))
      ((mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom)))
    d h1 (actPoint26 hP V a) hi

private theorem tautValue26 :
    ∃ a : HomotopyCategory.mk V ≅ HomotopyCategory.mk V,
      let m := (mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom)
      let c := diag26 (base26 hP V) ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)) m
      let i := (evalNatTransPi0Iso lTopYonedaLiftIso (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)))).toEquiv
      spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
        (twoVarHoFunctor ((SSet.uliftFunctor.{u+2,u+1}).obj P) P).map (tautSliceNatTrans hP) ≫
        eqToHom (twoVarHoFunctor_obj (etaleSliceOpFunctor hP ≫ lTopYoneda ≫ lTopSheafRestriction hP)))
        (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)))
        (twoVarPi0Equiv (smallToLargeSheaves.{u} P) V (ULift.up V)
          (class26 V (j26 V) (𝟙 _))) =
      cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) (sliceApp26 hP V)) (i.symm c) := by
  obtain ⟨a,ha⟩ := exists_aut_printedYonedaLiftIso_pi0 V
  have h1 := ha V (𝟙 _)
  rw [Category.id_comp] at h1
  let m := (mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom)
  let c := diag26 (base26 hP V) ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)) m
  let i := (evalNatTransPi0Iso lTopYonedaLiftIso (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)))).toEquiv
  have hi : spacesπ₀.map (evalNatTrans lTopYonedaLiftIso.hom (pt26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))))
      (i.symm c) = c := i.apply_symm_apply c
  refine ⟨a, ?_⟩
  rw [classId26]
  refine (spacesπ₀_evalNatTrans_congr (twoVarHoFunctor_map_tautSliceNatTrans_eq hP)
    (ULift.up (SSet.opObjEquiv.symm (ULift.up V), ULift.up V)) _).trans ?_
  exact triple26 hP V a h1 (i.symm c) hi

private theorem cancel26 {A D : Type v} {B C : Type*} (i : A ≃ B) (j : C ≃ B) (x : A) (m : C)
    (h : A = D) (he : cast h x = cast h (i.symm (j m))) : j.symm (i x) = m := by
  have ht := (Equiv.cast h).injective he
  rw [ht, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem isoLift26 (a : HomotopyCategory.mk V ≅ HomotopyCategory.mk V) :
    IsIso ((mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom)) := by
  change IsIso ((mapHomotopyCategory (etaleSliceOpFunctor hP)).map
    ((homotopyCategoryULiftUp.{u+2} P).map a.hom))
  infer_instance

private theorem recover26 (x : Lpt.{u}.op _⦋0⦌)
    (g : HomotopyCategory.mk (j26 V) ⟶ HomotopyCategory.mk ((res26 hP).app (op ⦋0⦌) x))
    (m : HomotopyCategory.mk (SSet.opObjEquiv.symm (base26 hP V)) ⟶ HomotopyCategory.mk x)
    {z : spaces.{u+2} _⦋0⦌}
    (H : lTopYonedaTwoVar.app (op ⦋0⦌) (pt26 hP V x) = z)
    (he : cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) H)
        (liftClass26 hP V x g) =
      cast (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) H)
        ((evalNatTransPi0Iso lTopYonedaLiftIso (pt26 hP V x)).toEquiv.symm
          (diag26 (base26 hP V) x m))) :
    chartEquiv26 hP V x g = m :=
  cancel26 (evalNatTransPi0Iso lTopYonedaLiftIso (pt26 hP V x)).toEquiv
    (diag26 (base26 hP V) x) (liftClass26 hP V x g) m
    (congrArg (fun z ↦ spacesπ₀.obj (HomotopyCategory.mk z)) H) he

private theorem tautIso26 :
    IsIso (chartEquiv26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))
      (evalNatTrans (tautSliceNatTrans hP) (ULift.up V))) := by
  obtain ⟨a,ha⟩ := tautValue26 hP V
  let m := (mapHomotopyCategory (etaleSliceOpFunctor hP)).map (hoULiftHomEquiv P V V a.hom)
  have h := liftTaut26 hP V (etaleSliceOpFunctor hP) (tautSliceNatTrans hP) (sliceApp26 hP V)
  have he := h.trans ha
  have heq := recover26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V))
    (evalNatTrans (tautSliceNatTrans hP) (ULift.up V)) m (sliceApp26 hP V) he
  rw [heq]
  exact isoLift26 hP V a

private theorem opPoint26 {A : SSet.{v}} {x y : A _⦋0⦌}
    (e : A.op.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) :
    ∃ γ : A.Edge x y, opEdge γ = e := by
  refine ⟨Edge.mk (SSet.opObjEquiv e.edge) ?_ ?_, ?_⟩
  · rw [SSet.δ_opObjEquiv]
    exact congrArg SSet.opObjEquiv e.tgt_eq
  · rw [SSet.δ_opObjEquiv]
    exact congrArg SSet.opObjEquiv e.src_eq
  · apply Edge.ext
    exact SSet.opObjEquiv.symm_apply_apply e.edge

-- In LTopᵒᵖ the image of the tautological map acts by precomposition.
-- Undo that isomorphism before choosing an edge for the given chart map.
private theorem point26 (x : Lpt.{u} _⦋0⦌)
    (g : HomotopyCategory.mk (j26 V) ⟶
      HomotopyCategory.mk ((res26 hP).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) :
    ∃ γ : Lpt.{u}.Edge x (base26 hP V),
      evalNatTrans (tautSliceNatTrans hP) (ULift.up V) ≫
        (mapHomotopyCategory (lTopSheafRestriction hP)).map
          (homMk ((opEdge γ).map lTopYoneda)) = g := by
  let t := evalNatTrans (tautSliceNatTrans hP) (ULift.up V)
  let a := chartEquiv26 hP V ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)) t
  have : IsIso a := tautIso26 hP V
  let m := inv a ≫ chartEquiv26 hP V (SSet.opObjEquiv.symm x) g
  obtain ⟨e,he⟩ : ∃ e : Lpt.{u}.op.Edge ((etaleSliceOpFunctor hP).app (op ⦋0⦌) (ULift.up V)) (SSet.opObjEquiv.symm x),
      homMk e = m := exists_edge_of_homotopyCategory_hom m
  obtain ⟨γ,rfl⟩ := opPoint26 (A := Lpt.{u}) (y := base26 hP V) (x := x) e
  refine ⟨γ, ?_⟩
  rw [SSet.mapHomotopyCategory_map_homMk]
  apply (chartEquiv26 hP V (SSet.opObjEquiv.symm x)).injective
  refine (chartNat26 hP V (opEdge γ) t).trans ?_
  rw [he]
  exact IsIso.hom_inv_id_assoc a _

private def coreEdge26 {X Y : LTopStrict.{u}}
    (γ : (inverseImageCore X.val.1 Y.val.1) _⦋0⦌) :
    Lpt.{u}.Edge (lTopVertex X) (lTopVertex Y) :=
  lTopEdge (X := X) (Y := Y) (mem_inverseImageFunctors.mp γ.1.2)

private theorem coreSurj26 {X Y : LTopStrict.{u}}
    (e : Lpt.{u}.Edge (lTopVertex X) (lTopVertex Y)) :
    ∃ γ : (inverseImageCore X.val.1 Y.val.1) _⦋0⦌, coreEdge26 (X := X) (Y := Y) γ = e := by
  refine ⟨inverseImageCoreVertex (isInverseImageFunctor_lTopEdgeFunctor e), ?_⟩
  refine Eq.trans ?_ (lTopEdge_lTopEdgeFunctor e)
  have h : ∀ (f g : X.val.1 ⟶ Y.val.1) (hf : IsInverseImageFunctor f)
      (hg : IsInverseImageFunctor g), f = g →
      lTopEdge (X := X) (Y := Y) hf = lTopEdge (X := X) (Y := Y) hg := by
    intro f g hf hg h
    subst g
    rfl
  apply h
  rw [inverseImageCoreVertex_val, inverseImageVertex_val, Equiv.symm_apply_apply]

/-- The representable map of the inverse-image point, based at the actual slice vertex. -/
private def sliceLeg26 (X : LTopStrict.{u})
    (γ : (inverseImageCore X.val.1 (etaleSliceObj hP V).val.1) _⦋0⦌) :=
  homMk ((opEdge ((coreEdge26 (X := X) (Y := etaleSliceObj hP V) γ).ofEq
    rfl (lTopVertex_etaleSliceObj hP V))).map lTopYoneda)

private theorem corePoint26 (X : LTopStrict.{u})
    (g : HomotopyCategory.mk (j26 V) ⟶
      HomotopyCategory.mk ((lTopSheafRestriction hP).app (op ⦋0⦌) (lTopRepresentable X))) :
    ∃ γ : (inverseImageCore X.val.1 (etaleSliceObj hP V).val.1) _⦋0⦌,
      evalNatTrans (tautSliceNatTrans hP) (ULift.up V) ≫
        (mapHomotopyCategory (lTopSheafRestriction hP)).map (sliceLeg26 hP V X γ) = g := by
  obtain ⟨e,he⟩ := point26 hP V (lTopVertex X) g
  obtain ⟨γ,hγ⟩ := coreSurj26 (X := X) (Y := etaleSliceObj hP V)
    (e.ofEq rfl (lTopVertex_etaleSliceObj hP V).symm)
  refine ⟨γ, ?_⟩
  unfold sliceLeg26
  rw [hγ]
  exact he

local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

private theorem one26 {K : SSet.{v}} {a b : K _⦋0⦌} (σ : K.Edge a b) :
    (SSet.yonedaEquiv.symm σ.edge).app (op ⦋0⦌) t₁ = b := by
  have h := σ.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

private theorem target26 {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    (lTopRepresentableEdge (X := X) (Y := Y) hf).app (op ⦋0⦌) t₁ =
      lTopRepresentable X := by
  rw [lTopRepresentableEdge_eq, presheaves.opEdgeMap_edge]
  exact congrArg (lTopYoneda.app (op ⦋0⦌)) (one26 (opEdge (lTopEdge (X := X) (Y := Y) hf)))

private theorem chartPoint26 (X : LTopStrict.{u})
    (α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2}))
    (ha : α.app (op ⦋0⦌) t₁ = lTopRepresentable X)
    (x : (largeSheaves.{u} P : SSet.{u+2}) _⦋0⦌)
    (hx : x.1 = printedYonedaVertex V)
    (g : (largeSheaves.{u} P : SSet.{u+2}).Edge x
      ((arrowEndpoint (largeSheaves.{u} P : SSet.{u+2}) 1).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (α ≫ lTopSheafRestriction hP)))) :
    ∃ γ : (inverseImageCore X.val.1 (etaleSliceObj hP V).val.1) _⦋0⦌,
      let h : x = j26 V := Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans hP) (ULift.up V) ≫
        (mapHomotopyCategory (lTopSheafRestriction hP)).map
          (sliceLeg26 hP V X γ ≫ eqToHom (congrArg HomotopyCategory.mk ha.symm)) =
      homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ lTopSheafRestriction hP) t₁) := by
  let h : x = j26 V := Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
  let R := mapHomotopyCategory (lTopSheafRestriction hP)
  let b := homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ lTopSheafRestriction hP) t₁)
  obtain ⟨γ,hγ⟩ := corePoint26 hP V X
    (eqToHom (congrArg HomotopyCategory.mk h.symm) ≫ b ≫
      R.map (eqToHom (congrArg HomotopyCategory.mk ha)))
  refine ⟨γ, ?_⟩
  dsimp only
  rw [Functor.map_comp, ← Category.assoc (evalNatTrans _ _), hγ]
  simp only [R, Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, eqToHom_trans_assoc, Category.id_comp]
  exact Category.comp_id b

/-- The point for the target equation of ChartSquares26, before choosing the
source or the square. The leg lives in hSh(LTopᵒᵖ) with exactly the target α(1). -/
private theorem slicePoint26 (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
    (π : GeometricMorphism.{u,u+1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u+1}) ⟶ X.val.1)) X.val.1)
    {P Q : SSet.{u+1}} (f : GeometricMorphism.{u,u+1} Q P) :
    let : P.Quasicategory := f.targetTopos.quasicategory
    let α := lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π)
    let R := lTopSheafRestriction f.targetTopos
    let ShP : SSet.{u+2} := largeSheaves.{u} P
    let p := arrowEndpoint ShP 1
    let w := functionSpaceVertexEquiv _ _ (α ≫ R)
    ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
      (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
      ∃ γ : (inverseImageCore X.val.1 (etaleSliceObj f.targetTopos V).val.1) _⦋0⦌,
        let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (ULift.up V) :=
          Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
        let ha : α.app (op ⦋0⦌) t₁ = lTopRepresentable X :=
          target26 (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
        eqToHom (congrArg HomotopyCategory.mk h) ≫
          evalNatTrans (tautSliceNatTrans f.targetTopos) (ULift.up V) ≫
            (mapHomotopyCategory R).map
              (sliceLeg26 f.targetTopos V X γ ≫ eqToHom (congrArg HomotopyCategory.mk ha.symm)) =
          homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ R) t₁) := by
  intro _ α R ShP p w V x hx g
  exact chartPoint26 f.targetTopos V X α
    (target26 (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)) x hx g

/-- Substitute an identified target component into the exact equation of
ChartSquares26. The point is chosen before d and k. -/
private theorem slicePointTarget26 (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
    (π : GeometricMorphism.{u,u+1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u+1}) ⟶ X.val.1)) X.val.1)
    {P Q : SSet.{u+1}} (f : GeometricMorphism.{u,u+1} Q P) :
    let : P.Quasicategory := f.targetTopos.quasicategory
    let α := lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π)
    let R := lTopSheafRestriction f.targetTopos
    let ψ := etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda
    let ShP : SSet.{u+2} := largeSheaves.{u} P
    let p := arrowEndpoint ShP 1
    let w := functionSpaceVertexEquiv _ _ (α ≫ R)
    ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
      (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
      ∃ γ : (inverseImageCore X.val.1 (etaleSliceObj f.targetTopos V).val.1) _⦋0⦌,
        let ha : α.app (op ⦋0⦌) t₁ = lTopRepresentable X :=
          target26 (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
        let m := sliceLeg26 f.targetTopos V X γ ≫ eqToHom (congrArg HomotopyCategory.mk ha.symm)
        ∀ (d : (Δ[1] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj P)
          (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
          (k : functorHomotopyObj (d ≫ ψ) ⟶ functorHomotopyObj α),
          HEq (evalNatTrans k t₁) m →
          let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
            rw [hd]
            exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
          eqToHom (congrArg HomotopyCategory.mk h) ≫
            evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
              (mapHomotopyCategory R).map (evalNatTrans k t₁) =
            homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ R) t₁) := by
  intro _ α R ψ ShP p w V x hx g
  obtain ⟨γ,hγ⟩ := slicePoint26 X U π f V x hx g
  refine ⟨γ, ?_⟩
  intro ha m d hd k hk
  suffices ∀ (z : ((SSet.uliftFunctor.{u+2,u+1}).obj P) _⦋0⦌) (_hz : z = ULift.up V)
      (l : HomotopyCategory.mk (ψ.app (op ⦋0⦌) z) ⟶ HomotopyCategory.mk (α.app (op ⦋0⦌) t₁)),
      HEq l m →
      ∀ h : x = (smallToLargeSheaves P).app (op ⦋0⦌) z,
        eqToHom (congrArg HomotopyCategory.mk h) ≫
          evalNatTrans (tautSliceNatTrans f.targetTopos) z ≫ (mapHomotopyCategory R).map l =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ R) t₁) by
    exact this _ hd (evalNatTrans k t₁) hk (by
      rw [hd]
      exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm))
  intro z hz l hl h
  subst z
  have hl' : l = m := eq_of_heq hl
  rw [hl']
  exact hγ

end
end HigherToposTheory.EtaleRepresentableUniversal

end
