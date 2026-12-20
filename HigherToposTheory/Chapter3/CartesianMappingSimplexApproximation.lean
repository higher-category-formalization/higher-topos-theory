module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
import all HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
public import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Marked Cartesian mapping-simplex approximations

HTT Proposition 3.2.2.11 (April 2017, printed pp. 184–185) states that a
marked family over a standard simplex factors through the final-fiber product
of a Cartesian mapping simplex and a quasi-equivalence. We reverse the family
and its base, apply the covariant construction, and retain the original
parameter, base projection, and strict comparison fibers.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

noncomputable section

private abbrev lastDiagramMap {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    D.obj (op (Fin.last n)) ⟶ D.obj (op i) :=
  D.map (homOfLE (Fin.le_last i)).op

set_option backward.isDefEq.respectTransparency false in
/-- The product with the last fiber maps into the printed model over the given simplex. -/
def cartesianMappingSimplexFinalProductMap {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    D.obj (op (Fin.last n)) ⊗ (Δ[n] : SSet.{u}) ⟶ cartesianMappingSimplex D where
  app d := ↾fun x ↦
    let f := stdSimplex.objEquiv x.2
    ⟨f, (lastDiagramMap D (mappingSimplexLastVertex f)).app d x.1⟩
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    let f := stdSimplex.objEquiv t
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h : lastDiagramMap D (mappingSimplexLastVertex (r.unop ≫ f)) =
        lastDiagramMap D (mappingSimplexLastVertex f) ≫ D.map (cartesianMappingSimplexLastVertexMap r f) := by
      rw [lastDiagramMap, ← D.map_comp]
      exact congrArg D.map (Subsingleton.elim _ _)
    change (lastDiagramMap D (mappingSimplexLastVertex (r.unop ≫ f))).app d'
        ((D.obj (op (Fin.last n))).map r x) =
      (D.map (cartesianMappingSimplexLastVertexMap r f)).app d'
        ((D.obj (op (mappingSimplexLastVertex f))).map r
          ((lastDiagramMap D (mappingSimplexLastVertex f)).app d x))
    rw [h, NatTrans.comp_app]
    exact congrArg ((D.map (cartesianMappingSimplexLastVertexMap r f)).app d')
      (ConcreteCategory.congr_hom ((lastDiagramMap D (mappingSimplexLastVertex f)).naturality r) x)

/-- The printed family map applies the actual transition out of the final diagram value. -/
theorem cartesianMappingSimplexFinalProductMap_app {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) (x : (D.obj (op (Fin.last n))).obj d) (t : (Δ[n] : SSet.{u}).obj d) :
    (cartesianMappingSimplexFinalProductMap D).app d (x, t) =
      let f := stdSimplex.objEquiv t
      ⟨f, (D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex f))).op).app d x⟩ := by
  unfold cartesianMappingSimplexFinalProductMap
  rfl

/-- The final product is over the second projection. -/
theorem cartesianMappingSimplexFinalProductMap_projection {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplexFinalProductMap D ≫ cartesianMappingSimplexProjection D =
      snd (D.obj (op (Fin.last n))) Δ[n] := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  exact Equiv.symm_apply_apply stdSimplex.objEquiv t

namespace MarkedSSet

/-- The projection of the printed marked mapping simplex to the sharp base. -/
@[expose] def markedCartesianMappingSimplexProjection {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    markedCartesianMappingSimplex D ⟶ sharp.obj Δ[n] :=
  ⟨cartesianMappingSimplexProjection D, fun _ ↦ trivial⟩

/-- The last-fiber family is marked since every transition preserves degenerate edges. -/
@[expose] def markedCartesianMappingSimplexFinalProductMap {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    flat.obj (D.obj (op (Fin.last n))) ⊗ sharp.obj Δ[n] ⟶ markedCartesianMappingSimplex D where
  hom := cartesianMappingSimplexFinalProductMap D
  map_mem {e} he := by
    obtain ⟨v, hv⟩ := he.1
    let edge : (Δ[1] : SSet.{u}) ⟶ D.obj (op (Fin.last n)) ⊗ Δ[n] := e
    change SSet.const v = edge ≫ fst _ _ at hv
    let w : (D.obj (op (Fin.last n))) _⦋1⦌ × (Δ[n] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv edge
    let f := stdSimplex.objEquiv w.2
    have hw : SSet.yonedaEquiv (edge ≫ fst _ _) = w.1 := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    have hdeg : w.1 ∈ (D.obj (op (Fin.last n))).degenerate 1 := by
      rw [← hw]
      exact (isDegenerateEdge_iff_mem_degenerate _).1 ⟨v, hv.symm⟩
    have hEdge : edge ≫ cartesianMappingSimplexFinalProductMap D =
        SSet.yonedaEquiv.symm (⟨f, (lastDiagramMap D (mappingSimplexLastVertex f)).app (op ⦋1⦌) w.1⟩ :
          (cartesianMappingSimplex D) _⦋1⦌) := by
      apply SSet.yonedaEquiv.injective
      have hApp := cartesianMappingSimplexFinalProductMap_app D (op ⦋1⦌) w.1 w.2
      exact (SSet.yonedaEquiv_comp edge _).trans (hApp.trans (Equiv.apply_symm_apply _ _).symm)
    change edge ≫ cartesianMappingSimplexFinalProductMap D ∈ cartesianMappingSimplexMarkedEdges D
    rw [hEdge]
    exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D f _).2
      (SSet.degenerate_app_apply hdeg (lastDiagramMap D (mappingSimplexLastVertex f)))

end MarkedSSet

/-- Reverse the opposite finite ordinal to recover an ordinary ordinal diagram. -/
@[expose] def reverseFromOpposite (n : ℕ) : (Fin (n + 1))ᵒᵖ ⥤ Fin (n + 1) where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private abbrev reversedDiagram {n : ℕ} (B : Fin (n + 1) ⥤ SSet.{u}) :=
  reverseFromOpposite n ⋙ B ⋙ SSet.opFunctor

private def reverseIndexInvolution (n : ℕ) :
    mappingSimplexReverse n ⋙ reverseFromOpposite n ≅ 𝟭 _ :=
  NatIso.ofComponents (fun i ↦ eqToIso (Fin.rev_rev i)) (fun _ ↦ Subsingleton.elim _ _)

private def reversedDiagramInvolution {n : ℕ} (B : Fin (n + 1) ⥤ SSet.{u}) :
    cartesianMappingSimplexCovariantDiagram (reversedDiagram B) ≅ B :=
  Functor.isoWhiskerRight (reverseIndexInvolution n) (B ⋙ SSet.opFunctor ⋙ SSet.opFunctor) ≪≫
    Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft B SSet.opFunctorCompOpFunctorIso ≪≫ Functor.rightUnitor B

private theorem oppositeBaseCocartesian {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (hp : IsCartesianFibration p) : IsCocartesianFibration (cartesianMappingSimplexOppositeBaseMap p) :=
  (isCocartesianFibration_iff_shared _).2 (cocartesianFibrations_comp _ _
    ((cartesianFibrations_iff_op_cocartesianFibrations p).1 ((isCartesianFibration_iff_shared p).1 hp))
    (cocartesianFibrations_of_isIso _))

private theorem cocartesianEdge_comp_iso_iff {X S T : SSet.{u}} (p : X ⟶ S)
    (b : S ≅ T) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge (p ≫ b.hom) e ↔ IsCocartesianEdge p e := by
  simp only [isCocartesianEdge_iff_shared]
  constructor
  · intro h
    have h' := isCocartesianEdge_comp (p ≫ b.hom) b.inv e h
      (isCocartesianEdge_of_leftFibrations _ (MorphismProperty.rlp_of_isIso _ _) _)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  · intro h
    exact isCocartesianEdge_comp p b.hom e h
      (isCocartesianEdge_of_leftFibrations _ (MorphismProperty.rlp_of_isIso _ _) _)

/-- Opposing the edge obtained by undoing simplicial opposition recovers the original edge. -/
theorem opEdgeMap_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    opEdgeMap (MarkedSSet.unopEdge e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  change SSet.opObjEquiv.symm (SSet.yonedaEquiv (MarkedSSet.unopEdge e)) = _
  rw [MarkedSSet.yonedaEquiv_unopEdge, Equiv.symm_apply_apply]

open MarkedSSet

set_option backward.isDefEq.respectTransparency false in
private def naturalOppositeTargetIso {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (hp : IsCartesianFibration p) :
    (natural p hp).op ≅ naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p)
        (oppositeBaseCocartesian p hp) where
  hom := ⟨𝟙 _, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{u}) ⟶ X.op := e
    change IsCartesianEdge p (unopEdge e') at he
    change IsCocartesianEdge (cartesianMappingSimplexOppositeBaseMap p) (e' ≫ 𝟙 X.op)
    rw [Category.comp_id, cocartesianEdge_comp_iso_iff]
    have h := (isCartesianEdge_iff_isCocartesianEdge_op p (unopEdge e')).1 he
    rwa [opEdgeMap_unopEdge] at h⟩
  inv := ⟨𝟙 _, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{u}) ⟶ X.op := e
    change IsCocartesianEdge (cartesianMappingSimplexOppositeBaseMap p) e' at he
    change IsCartesianEdge p (unopEdge (e' ≫ 𝟙 X.op))
    rw [Category.comp_id, isCartesianEdge_iff_isCocartesianEdge_op, opEdgeMap_unopEdge]
    exact (cocartesianEdge_comp_iso_iff _ _ _).1 he⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp (𝟙 X.op))
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp (𝟙 X.op))

private theorem naturalOppositeTargetIso_overBase {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (hp : IsCartesianFibration p) :
    (naturalOppositeTargetIso p hp).hom ≫
      naturalCocartesianHom (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp) =
    oppositeFunctor.map (naturalHom p hp) ≫ (sharpSimplexOppositeIso ⦋n⦌).hom := by
  apply MarkedSSet.hom_ext
  rw [comp_hom, comp_hom, oppositeFunctor_map_hom, sharpSimplexOppositeIso_hom_hom]
  exact Category.id_comp _

private abbrev oppositeFamily {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp) :
    flat.obj A.op ⊗ sharp.obj Δ[n] ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp) :=
  (oppositeMarkedFamilyIso A n).inv ≫ oppositeFunctor.map s ≫ (naturalOppositeTargetIso p hp).hom

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeFamily_overBase {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (hs : s ≫ naturalHom p hp = snd _ _) :
    oppositeFamily hp s ≫ naturalCocartesianHom (cartesianMappingSimplexOppositeBaseMap p)
        (oppositeBaseCocartesian p hp) = snd _ _ := by
  apply MarkedSSet.hom_ext
  let E := oppositeMarkedFamilyIso A n
  let j := stdSimplex.opIso.{u} ⦋n⦌
  have h := congrArg Hom.hom hs
  change s.hom ≫ p = snd A Δ[n] at h
  have hsnd := congrArg Hom.hom (oppositeMarkedFamilyIso_hom_snd A n)
  have he : E.hom.hom ≫ snd A.op Δ[n] = SSet.opFunctor.map (snd A Δ[n]) ≫ j.hom := by
    simpa only [E, j, comp_hom, snd_hom, oppositeFunctor_map_hom,
      sharpSimplexOppositeIso_hom_hom] using hsnd
  have hi : E.inv.hom ≫ E.hom.hom = 𝟙 (A.op ⊗ (Δ[n] : SSet.{u})) :=
    congrArg Hom.hom E.inv_hom_id
  change (E.inv.hom ≫ SSet.opFunctor.map s.hom ≫ 𝟙 X.op) ≫
    (SSet.opFunctor.map p ≫ j.hom) = snd A.op Δ[n]
  calc
    _ = E.inv.hom ≫ SSet.opFunctor.map (s.hom ≫ p) ≫ j.hom := by
      simp only [Functor.map_comp, Category.assoc]
      exact congrArg (fun f : X.op ⟶ Δ[n] ↦ E.inv.hom ≫ SSet.opFunctor.map s.hom ≫ f)
        (Category.id_comp (SSet.opFunctor.map p ≫ j.hom))
    _ = E.inv.hom ≫ E.hom.hom ≫ snd A.op Δ[n] := by rw [h, he]
    _ = _ := by
      rw [← Category.assoc, hi]
      exact Category.id_comp (snd A.op (Δ[n] : SSet.{u}))

private def markedDiagramMap {n : ℕ} {B C : Fin (n + 1) ⥤ SSet.{u}}
    (η : B ⟶ C) : markedCovariantMappingSimplex B ⟶ markedCovariantMappingSimplex C :=
  ⟨covariantMappingSimplexDiagramMap η, fun h ↦ covariantMappingSimplexDiagramMap_mem_markedEdges η h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem markedInitialProduct_diagramMap {n : ℕ} {B C : Fin (n + 1) ⥤ SSet.{u}}
    (η : B ⟶ C) :
    markedCovariantMappingSimplexInitialProductMap B ≫ markedDiagramMap η =
      (flat.map (η.app 0) ▷ sharp.obj Δ[n]) ≫ markedCovariantMappingSimplexInitialProductMap C := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let f := stdSimplex.objEquiv t
  let k := homOfLE (Fin.zero_le (f.toOrderHom 0))
  simp only [comp_hom, whiskerRight_hom, markedCovariantMappingSimplexInitialProductMap_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  change ((covariantMappingSimplexDiagramMap η).app d) ((covariantMappingSimplexInitialProductMap B).app d (x,t)) =
    (covariantMappingSimplexInitialProductMap C).app d ((η.app 0).app d x, t)
  rw [covariantMappingSimplexInitialProductMap_app, covariantMappingSimplexInitialProductMap_app]
  change (⟨f, (η.app (f.toOrderHom 0)).app d ((B.map k).app d x)⟩ : (covariantMappingSimplex C).obj d) =
    ⟨f, (C.map k).app d ((η.app 0).app d x)⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality k) d) x

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeMarkedFamilyIso_hom_app {n : ℕ} {A : SSet.{u}}
    (d : SimplexCategoryᵒᵖ) (x : A.obj d) (t : (Δ[n] : SSet.{u}).obj d) :
    (oppositeMarkedFamilyIso A n).hom.hom.app d (SSet.opObjEquiv.symm (x, t)) =
      (SSet.opObjEquiv.symm x, stdSimplex.objEquiv.symm
        (SimplexCategory.rev.map (stdSimplex.objEquiv t))) := by
  apply Prod.ext
  · have h := congrArg (fun g : (A ⊗ (Δ[n] : SSet.{u})).op ⟶ A.op ↦
        g.app d (SSet.opObjEquiv.symm (x, t)))
      (congrArg Hom.hom (oppositeMarkedFamilyIso_hom_fst A n))
    change _ = ((SSet.opFunctor.map (fst A Δ[n])) ≫ 𝟙 A.op).app d
      (SSet.opObjEquiv.symm (x, t)) at h
    rw [Category.comp_id, SSet.opFunctor_map, Equiv.apply_symm_apply] at h
    exact h
  · have h := congrArg Hom.hom (oppositeMarkedFamilyIso_hom_snd A n)
    rw [comp_hom, comp_hom, oppositeFunctor_map_hom, sharpSimplexOppositeIso_hom_hom] at h
    have he := congrArg (fun g : (A ⊗ (Δ[n] : SSet.{u})).op ⟶ Δ[n] ↦
      g.app d (SSet.opObjEquiv.symm (x, t))) h
    change _ = (stdSimplex.opIso ⦋n⦌).hom.app d
      ((SSet.opFunctor.map (snd A Δ[n])).app d (SSet.opObjEquiv.symm (x, t))) at he
    rw [SSet.opFunctor_map, Equiv.apply_symm_apply] at he
    exact he

private theorem app_transition_cast {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {i j : Fin (n + 1)} (h : i = j) (a : op (Fin.last n) ⟶ op i)
    (b : op (Fin.last n) ⟶ op j) (d : SimplexCategoryᵒᵖ) (x : (D.obj (op (Fin.last n))).obj d) :
    cast (congrArg (fun k ↦ (D.obj (op k)).obj d) h) ((D.map a).app d x) = (D.map b).app d x := by
  subst j
  have : b = a := Subsingleton.elim _ _
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem oppositeFinalProduct_initialProduct {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    oppositeFunctor.map (markedCartesianMappingSimplexFinalProductMap D ≫
      (markedCartesianMappingSimplexOppositeIso D).hom) ≫
        (opOpIso (markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D))).hom =
      (oppositeMarkedFamilyIso (D.obj (op (Fin.last n))) n).hom ≫
        markedCovariantMappingSimplexInitialProductMap (cartesianMappingSimplexCovariantDiagram D) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨⟨x, t⟩, rfl⟩ := SSet.opObjEquiv.symm.surjective w
  let B := cartesianMappingSimplexCovariantDiagram D
  let f := stdSimplex.objEquiv t
  simp only [comp_hom, oppositeFunctor_map_hom, opOpIso_hom_hom,
    markedCartesianMappingSimplexOppositeIso_hom_hom, Functor.map_comp,
    markedCovariantMappingSimplexInitialProductMap_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  change SSet.opObjEquiv ((cartesianMappingSimplexOppositeIso D).hom.app d
      ((cartesianMappingSimplexFinalProductMap D).app d (x, t))) =
    (covariantMappingSimplexInitialProductMap B).app d
      ((oppositeMarkedFamilyIso (D.obj (op (Fin.last n))) n).hom.hom.app d
        (SSet.opObjEquiv.symm (x, t)))
  rw [cartesianMappingSimplexFinalProductMap_app, cartesianMappingSimplexOppositeIso_hom_app,
    oppositeMarkedFamilyIso_hom_app, covariantMappingSimplexInitialProductMap_app]
  let k := homOfLE (Fin.zero_le ((SimplexCategory.rev.map f).toOrderHom 0))
  refine Sigma.ext rfl (heq_of_eq ?_)
  change SSet.opObjEquiv.symm
    (cast (congrArg (fun i ↦ (D.obj (op i)).obj d) (mappingSimplexFirstVertex_rev f).symm)
      ((lastDiagramMap D (mappingSimplexLastVertex f)).app d x)) =
    SSet.opObjEquiv.symm
      ((D.map ((mappingSimplexReverse n).map k)).app d x)
  exact congrArg SSet.opObjEquiv.symm (app_transition_cast D (mappingSimplexFirstVertex_rev f).symm _ _ _ _)


private theorem map_opOpIso_hom (Y : MarkedSSet.{u}) :
    oppositeFunctor.map (opOpIso Y).hom = (opOpIso Y.op).hom := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private abbrev reflectedComparison {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]} (hp : IsCartesianFibration p)
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp)) :
    markedCartesianMappingSimplex D ⟶ natural p hp :=
  (markedCartesianMappingSimplexOppositeIso D).hom ≫
    oppositeFunctor.map (z ≫ (naturalOppositeTargetIso p hp).inv) ≫ (opOpIso (natural p hp)).hom

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem oppositeReflectedComparison {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp)) :
    oppositeFunctor.map (reflectedComparison hp D z) =
      oppositeFunctor.map (markedCartesianMappingSimplexOppositeIso D).hom ≫
        (opOpIso (markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D))).hom ≫
          z ≫ (naturalOppositeTargetIso p hp).inv := by
  let t := z ≫ (naturalOppositeTargetIso p hp).inv
  have h := oppositeFunctorCompIso.hom.naturality t
  change oppositeFunctor.map (oppositeFunctor.map t) ≫ (opOpIso (natural p hp).op).hom =
    (opOpIso (markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D))).hom ≫ t at h
  change oppositeFunctor.map ((markedCartesianMappingSimplexOppositeIso D).hom ≫
    oppositeFunctor.map t ≫ (opOpIso (natural p hp)).hom) = _
  calc
    _ = oppositeFunctor.map (markedCartesianMappingSimplexOppositeIso D).hom ≫
        (oppositeFunctor.map (oppositeFunctor.map t) ≫
          oppositeFunctor.map (opOpIso (natural p hp)).hom) := by
      simp only [Functor.map_comp]
    _ = _ := by rw [map_opOpIso_hom, h]

private theorem oppositeSimplexHom_squared (n : ℕ) :
    SSet.opFunctor.map (stdSimplex.opIso.{u} ⦋n⦌).hom ≫ (stdSimplex.opIso ⦋n⦌).hom =
      SSet.opFunctorCompOpFunctorIso.hom.app (Δ[n] : SSet.{u}) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u}
    (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u} x))))) = x
  rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map]
  exact Equiv.symm_apply_apply _ _

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeSimplexInv_comp_involution (n : ℕ) :
    SSet.opFunctor.map (stdSimplex.opIso.{u} ⦋n⦌).inv ≫
      SSet.opFunctorCompOpFunctorIso.hom.app (Δ[n] : SSet.{u}) = (stdSimplex.opIso ⦋n⦌).hom := by
  rw [← oppositeSimplexHom_squared, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    SSet.opFunctor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedComparison_hom {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp)) :
    (reflectedComparison hp D z).hom = (cartesianMappingSimplexOppositeIso D).hom ≫
      SSet.opFunctor.map z.hom ≫ SSet.opFunctorCompOpFunctorIso.hom.app X := by
  let zh : covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶ X.op := z.hom
  simp only [reflectedComparison, comp_hom, markedCartesianMappingSimplexOppositeIso_hom_hom]
  change (cartesianMappingSimplexOppositeIso D).hom ≫ SSet.opFunctor.map (zh ≫ 𝟙 X.op) ≫
    SSet.opFunctorCompOpFunctorIso.hom.app X = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedComparison_overBase {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp))
    (h : z.hom ≫ cartesianMappingSimplexOppositeBaseMap p =
      covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D)) :
    (reflectedComparison hp D z).hom ≫ p = cartesianMappingSimplexProjection D := by
  let e := cartesianMappingSimplexOppositeIso D
  let P := covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D)
  have hz : z.hom ≫ SSet.opFunctor.map p = P ≫ (stdSimplex.opIso ⦋n⦌).inv := by
    change z.hom ≫ SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom = P at h
    let j := stdSimplex.opIso.{u} ⦋n⦌
    let zh : covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶ X.op := z.hom
    change zh ≫ SSet.opFunctor.map p = P ≫ j.inv
    apply (cancel_mono j.hom).1
    calc
      _ = P := (Category.assoc zh _ _).trans h
      _ = _ := ((Category.assoc P j.inv j.hom).trans
        ((congrArg (P ≫ ·) j.inv_hom_id).trans (Category.comp_id P))).symm

  have hI := SSet.opFunctorCompOpFunctorIso.hom.naturality p
  change SSet.opFunctor.map (SSet.opFunctor.map p) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
    SSet.opFunctorCompOpFunctorIso.hom.app X ≫ p at hI
  calc
    _ = e.hom ≫ SSet.opFunctor.map (z.hom ≫ SSet.opFunctor.map p) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app _ := by
      rw [reflectedComparison_hom]
      simp only [Functor.map_comp, Category.assoc, hI]
      rfl
    _ = cartesianMappingSimplexProjection D := by
      erw [hz, Functor.map_comp, Category.assoc, oppositeSimplexInv_comp_involution]
      exact cartesianMappingSimplexOppositeIso_projection D

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeComparison_reflected {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp)) :
    cartesianMappingSimplexOppositeComparison D (reflectedComparison hp D z).hom = z.hom := by
  let V := covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)
  let e := cartesianMappingSimplexOppositeIso D
  let zh : V ⟶ X.op := z.hom
  let q : cartesianMappingSimplex D ⟶ X := (reflectedComparison hp D z).hom
  have he : SSet.opFunctor.map q =
      SSet.opFunctor.map e.hom ≫ SSet.opFunctorCompOpFunctorIso.hom.app V ≫ zh := by
    have hq : q = e.hom ≫ SSet.opFunctor.map zh ≫ SSet.opFunctorCompOpFunctorIso.hom.app X :=
      reflectedComparison_hom hp D z
    have hN : SSet.opFunctor.map (SSet.opFunctor.map zh) ≫ SSet.opFunctorCompOpFunctorIso.hom.app X.op =
        SSet.opFunctorCompOpFunctorIso.hom.app V ≫ zh :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality zh
    have hO : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app X) =
        SSet.opFunctorCompOpFunctorIso.hom.app X.op := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [hq, Functor.map_comp, Functor.map_comp, hO, hN]
  change SSet.opFunctorCompOpFunctorIso.inv.app V ≫ SSet.opFunctor.map (e.inv ≫ q) = zh
  rw [Functor.map_comp, he, ← Category.assoc (SSet.opFunctor.map e.inv), ← Functor.map_comp,
    Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedComparison_quasiEquivalence {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp))
    (hz : IsCovariantMappingSimplexQuasiEquivalence (cartesianMappingSimplexCovariantDiagram D)
      (cartesianMappingSimplexOppositeBaseMap p) z.hom) :
    IsCartesianMappingSimplexQuasiEquivalence D p (reflectedComparison hp D z).hom := by
  let q := reflectedComparison hp D z
  have h := reflectedComparison_overBase hp D z hz.overBase
  refine ⟨(isCartesianFibration_iff_shared p).1 hp, h, fun e he ↦ q.map_mem he, ?_⟩
  have hOpp : IsCovariantMappingSimplexQuasiEquivalence (cartesianMappingSimplexCovariantDiagram D)
      (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexOppositeComparison D q.hom) := by
    exact (oppositeComparison_reflected hp D z).symm ▸ hz
  have hRev (j : Fin (n + 1)) :
      categoricalEquivalences (cartesianMappingSimplexFiberComparison D p q.hom h j.rev) := by
    have hf := hOpp.fiberwise j
    erw [cartesianMappingSimplexOppositeFiberComparison_eq D p q.hom h j] at hf
    exact (categoricalEquivalences_op_iff _).1
      ((categoricalEquivalences.cancel_right_of_respectsIso _ _).1 hf)
  intro i
  change categoricalEquivalences (cartesianMappingSimplexFiberComparison D p q.hom h i)
  exact Fin.rev_rev i ▸ hRev i.rev


set_option backward.isDefEq.respectTransparency false in
private theorem reflectedComparison_factorization {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (a : A ⟶ D.obj (op (Fin.last n))) (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (z : markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶
      naturalCocartesian (cartesianMappingSimplexOppositeBaseMap p) (oppositeBaseCocartesian p hp))
    (h : (flat.map (SSet.opFunctor.map a) ▷ sharp.obj Δ[n]) ≫
      markedCovariantMappingSimplexInitialProductMap (cartesianMappingSimplexCovariantDiagram D) ≫ z =
      oppositeFamily hp s) :
    (flat.map a ▷ sharp.obj Δ[n]) ≫ markedCartesianMappingSimplexFinalProductMap D ≫
      reflectedComparison hp D z = s := by
  let : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  apply oppositeFunctor.map_injective
  let α := flat.map a ▷ sharp.obj (Δ[n] : SSet.{u})
  let β := flat.map (SSet.opFunctor.map a) ▷ sharp.obj (Δ[n] : SSet.{u})
  let P := markedCartesianMappingSimplexFinalProductMap D
  let P' := markedCovariantMappingSimplexInitialProductMap (cartesianMappingSimplexCovariantDiagram D)
  let q := reflectedComparison hp D z
  let τ := naturalOppositeTargetIso p hp
  let EA := oppositeMarkedFamilyIso A n
  let ED := oppositeMarkedFamilyIso (D.obj (op (Fin.last n))) n
  have hα : oppositeFunctor.map α ≫ ED.hom = EA.hom ≫ β := by
    have hs : sharp.map (stdSimplex.{u}.map (𝟙 ⦋n⦌)) = 𝟙 _ :=
      (congrArg sharp.map (CategoryTheory.Functor.map_id stdSimplex.{u} ⦋n⦌)).trans (CategoryTheory.Functor.map_id sharp _)
    have hr : SimplexCategory.rev.map (𝟙 ⦋n⦌) = (𝟙 ⦋n⦌) :=
      CategoryTheory.Functor.map_id SimplexCategory.rev _
    have hr' : sharp.map (stdSimplex.{u}.map (SimplexCategory.rev.map (𝟙 ⦋n⦌))) =
        𝟙 (sharp.obj (Δ[n] : SSet.{u})) :=
      (congrArg (fun g : ⦋n⦌ ⟶ ⦋n⦌ ↦ sharp.map (stdSimplex.{u}.map g)) hr).trans hs
    have hn := oppositeMarkedFamilyIso_naturality a (𝟙 ⦋n⦌)
    erw [hr', hs, tensorHom_id, tensorHom_id] at hn
    exact hn
  have hP : oppositeFunctor.map (P ≫ q) = ED.hom ≫ P' ≫ z ≫ τ.inv := by
    calc
      _ = (oppositeFunctor.map P ≫ oppositeFunctor.map (markedCartesianMappingSimplexOppositeIso D).hom) ≫
          (opOpIso (markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D))).hom ≫
            z ≫ τ.inv := by
        calc
          _ = oppositeFunctor.map P ≫ oppositeFunctor.map q := Functor.map_comp _ _ _
          _ = _ := by erw [show oppositeFunctor.map q = _ from oppositeReflectedComparison hp D z,
            Category.assoc]
      _ = _ := by rw [← Functor.map_comp, oppositeFinalProduct_initialProduct_assoc]

  change oppositeFunctor.map (α ≫ P ≫ q) = oppositeFunctor.map s
  rw [Functor.map_comp, hP, ← Category.assoc (oppositeFunctor.map α) ED.hom, hα,
    Category.assoc EA.hom]
  change EA.hom ≫ β ≫ P' ≫ z ≫ τ.inv = _
  rw [← Category.assoc P', ← Category.assoc β, h]
  change EA.hom ≫ (EA.inv ≫ oppositeFunctor.map s ≫ τ.hom) ≫ τ.inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- HTT Proposition 3.2.2.11. The supplied marked family factors on the same
base through the final product of the printed marked mapping simplex and an
actual Cartesian quasi-equivalence. -/
theorem exists_cartesianMappingSimplexApproximation {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCartesianFibration p)
    (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ natural p hp)
    (hs : s ≫ naturalHom p hp = snd _ _) :
    ∃ (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (a : A ⟶ D.obj (op (Fin.last n)))
      (f : markedCartesianMappingSimplex D ⟶ natural p hp),
      f ≫ naturalHom p hp = markedCartesianMappingSimplexProjection D ∧
        IsCartesianMappingSimplexQuasiEquivalence D p f.hom ∧
        (flat.map a ▷ sharp.obj Δ[n]) ≫ markedCartesianMappingSimplexFinalProductMap D ≫ f = s := by
  obtain ⟨B, b, f, _, hq, hb, _, _⟩ := exists_covariantMappingSimplexApproximation
    (oppositeBaseCocartesian p hp) (oppositeFamily hp s) (oppositeFamily_overBase hp s hs)
  let D := reversedDiagram B
  let η := reversedDiagramInvolution B
  let a : A ⟶ D.obj (op (Fin.last n)) :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage (b ≫ η.inv.app 0)
  have ha : SSet.opFunctor.map a = b ≫ η.inv.app 0 :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  let z := markedDiagramMap η.hom ≫ f
  have hZ : IsCovariantMappingSimplexQuasiEquivalence (cartesianMappingSimplexCovariantDiagram D)
      (cartesianMappingSimplexOppositeBaseMap p) z.hom :=
    covariantMappingSimplexQuasiEquivalence_diagramMap hq η.hom
      (fun _ ↦ categoricalEquivalences.of_isIso _)
  have hCov : (flat.map (SSet.opFunctor.map a) ▷ sharp.obj Δ[n]) ≫
      markedCovariantMappingSimplexInitialProductMap (cartesianMappingSimplexCovariantDiagram D) ≫ z =
      oppositeFamily hp s := by
    change _ ≫ markedCovariantMappingSimplexInitialProductMap _ ≫ markedDiagramMap η.hom ≫ f = _
    rw [← Category.assoc (markedCovariantMappingSimplexInitialProductMap _),
      markedInitialProduct_diagramMap]
    have hpair : (flat.map (SSet.opFunctor.map a) ▷ sharp.obj Δ[n]) ≫
        (flat.map (η.hom.app 0) ▷ sharp.obj Δ[n]) = (flat.map b ▷ sharp.obj Δ[n]) := by
      let Z := sharp.obj (Δ[n] : SSet.{u})
      let a' : A.op ⟶ (cartesianMappingSimplexCovariantDiagram D).obj 0 := SSet.opFunctor.map a
      let eta := η.hom.app 0
      have hc : a' ≫ eta = b := (congrArg (· ≫ eta) ha).trans
        ((Category.assoc b (η.inv.app 0) eta).trans
          ((congrArg (b ≫ ·) (Iso.inv_hom_id_app η 0)).trans (Category.comp_id b)))
      calc
        _ = (flat.map a' ≫ flat.map eta) ▷ Z := (MonoidalCategory.comp_whiskerRight _ _ _).symm
        _ = _ := congrArg (· ▷ Z) ((flat.map_comp a' eta).symm.trans (congrArg flat.map hc))
    calc
      _ = ((flat.map (SSet.opFunctor.map a) ▷ sharp.obj Δ[n]) ≫
        (flat.map (η.hom.app 0) ▷ sharp.obj Δ[n])) ≫ markedCovariantMappingSimplexInitialProductMap B ≫ f :=
          (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ markedCovariantMappingSimplexInitialProductMap B ≫ f) hpair |>.trans hb
  refine ⟨D, a, reflectedComparison hp D z, ?_,
    reflectedComparison_quasiEquivalence hp D z hZ,
    reflectedComparison_factorization hp D a s z hCov⟩
  exact MarkedSSet.hom_ext (reflectedComparison_overBase hp D z hZ.overBase)

end

end HigherToposTheory
