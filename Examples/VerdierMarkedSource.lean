module

import HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter7.VerdierSphereCoordinates
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all Examples.VerdierMarkedIndex

/-! Two actual refinements act differently on the free vertex of the same based sphere. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierMarkedSourceExample

open LocalModelStructure HypercoverIndex StrictLocalLifting VerdierClasses
open HypercoverIndexExample

noncomputable section
local instance : EnrichedOrdinaryCategory SSet (Siteᵒᵖ ⥤ SSet) :=
  diagramSimplicialEnrichment Siteᵒᵖ

private theorem movingArrows :
    ∃ (a b : Marked source) (f g : a ⟶ b), f.hom.left.hom.left ≠ g.hom.left.hom.left := by
  obtain ⟨H, hne⟩ := moving
  let z (i : Fin 2) := SSet.yonedaEquiv (stdSimplex.δ i ≫ H)
  let r := (vertexEquiv source target).symm (z 1)
  let s := (vertexEquiv source target).symm (z 0)
  let q : target ⟶ source :=
    ObjectProperty.homMk (Over.homMk target.obj.hom (Category.comp_id _))
  let a := marked (𝟙 source) StrictLocalAcyclic.id
  let b := marked q ((objectClass.isHypercover _ target.property).1)
  let asMarked (e : source ⟶ target) : a ⟶ b :=
    ObjectProperty.homMk (Over.homMk e
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w e.hom))))
  refine ⟨a, b, asMarked r, asMarked s, fun h ↦ ?_⟩
  have he : r = s := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)
  have ez : z 1 = z 0 :=
    ((vertexEquiv source target).apply_symm_apply (z 1)).symm.trans
      ((congrArg (vertexEquiv source target) he).trans
        ((vertexEquiv source target).apply_symm_apply (z 0)))
  exact hne (SSet.yonedaEquiv.injective ez.symm)

/-- On the moving fixture the same sphere pulls back to distinct representatives
with the same prescribed point. -/
theorem moving_marked_pullback :
    ∃ (a b : Marked source) (f g : a ⟶ b)
      (F : Siteᵒᵖ ⥤ SSet) (v : source.obj.left ⟶ F) (z : SphereMaps 0 (mark b).hom.left v),
      markedPullback f z ≠ markedPullback g z := by
  obtain ⟨a, b, f, g, hne⟩ := movingArrows
  let P := b.obj.left.obj.left
  let A := a.obj.left.obj.left
  let F := P ⨿ source.obj.left
  let v : source.obj.left ⟶ F := coprod.inr
  let T := (diagramTensorBifunctor Siteᵒᵖ).obj P
  let : T.IsLeftAdjoint := ((diagramSimplicialTensorCotensor Siteᵒᵖ).tensorHom.adj P).isLeftAdjoint
  let B : SSet := ∂Δ[0]
  have hB : IsInitial B := by
    change IsInitial ((boundary 0 : (Δ[0] : SSet).Subcomplex) : SSet)
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let hp := (IsPushout.of_hasPushout (boundary 0).ι (stdSimplex.isTerminalObj₀.from B)).map T
  let p := pulledPoint (mark b).hom.left v
  let j : (Δ[0] : SSet) ⟶ QuotientSphere 0 := pushout.inl _ _
  let z : SphereMaps 0 (mark b).hom.left v :=
    ⟨hp.desc (presheafTensorFst P Δ[0] ≫ coprod.inl) p ((hB.isInitialObj T).hom_ext _ _),
      hp.inr_desc ..⟩
  have hj : presheafTensorMapRight P j ≫ z.val = presheafTensorFst P Δ[0] ≫ coprod.inl :=
    hp.inl_desc ..
  have hj' (e : a ⟶ b) :
      presheafTensorMapRight A j ≫ (markedPullback e z).val =
        presheafTensorFst A Δ[0] ≫ e.hom.left.hom.left ≫ coprod.inl := by
    rw [markedPullback_val, ← Category.assoc, ((diagramTensorBifunctor Siteᵒᵖ).map
      e.hom.left.hom.left).naturality j, Category.assoc]
    change presheafTensorMapLeft e.hom.left.hom.left Δ[0] ≫ presheafTensorMapRight P j ≫ z.val = _
    rw [hj]
    rfl
  refine ⟨a, b, f, g, F, v, z, fun h => hne ?_⟩
  have he := congrArg (fun m : SphereMaps 0 (mark a).hom.left v =>
    presheafTensorMapRight A j ≫ m.val) h
  change _ = _ at he
  rw [hj' f, hj' g] at he
  have hh := (simplicialPresheafMappingVertexEquiv A F).injective (by
    simpa only [simplicialPresheafMappingVertexEquiv_apply] using he)
  exact (cancel_mono (coprod.inl : P ⟶ F)).1 hh

/-- Postcomposition with the actual coproduct inclusion preserves both
distinct strict pullback representatives and the formula on their classes. -/
theorem moving_marked_replacement :
    ∃ (a b : Marked source) (f g : a ⟶ b)
      (F : Siteᵒᵖ ⥤ SSet) (v : source.obj.left ⟶ F) (z : SphereMaps 0 (mark b).hom.left v),
      let η : F ⟶ F ⨿ F := coprod.inl
      postSphere (markedPullback f z) η ≠ postSphere (markedPullback g z) η ∧
        (markedReplacement η).app (op a) ((markedSource source 0 v).map f.op (Quot.mk _ z)) =
          Quot.mk _ (postSphere (markedPullback f z) η) := by
  obtain ⟨a, b, f, g, F, v, z, h⟩ := moving_marked_pullback
  refine ⟨a, b, f, g, F, v, z, ?_, rfl⟩
  intro he
  apply h
  apply Subtype.ext
  exact (cancel_mono (coprod.inl : F ⟶ F ⨿ F)).1 (congrArg Subtype.val he)

private theorem cancel_acyclic_bot {C : Type u} [SmallCategory C]
    {P A B : Cᵒᵖ ⥤ SSet.{u}} {r : P ⟶ A} (hr : StrictLocalAcyclic ⊥ r)
    {f g : A ⟶ B} (h : r ≫ f = r ≫ g) : f = g := by
  apply NatTrans.ext
  funext T
  ext n x
  let i := (⊥ : (Δ[n.unop.len] : SSet.{u}).Subcomplex).ι
  let e : IsInitial ((⊥ : (Δ[n.unop.len] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.isInitialBot
  let a := e.to (P.obj T)
  let b : (Δ[n.unop.len] : SSet.{u}) ⟶ A.obj T :=
    SSet.yonedaEquiv.symm (show (A.obj T) _⦋n.unop.len⦌ from x)
  have sq : a ≫ r.app T = i ≫ b := e.hom_ext _ _
  obtain ⟨S, hS, lift⟩ := (locallyLift_iff_exists ⊥ i r).1
    (localLift_finite_mono ⊥ i hr) T.unop a b sq
  rw [GrothendieckTopology.bot_covering] at hS
  subst S
  obtain ⟨l, _, hl⟩ := lift (𝟙 T.unop) trivial
  have h' : l ≫ r.app T = b := by simpa using hl
  have hx := congrArg SSet.yonedaEquiv h'
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hx
  rw [← hx]
  exact congrArg (fun k : P ⟶ B => (k.app T).app n (SSet.yonedaEquiv l)) h

/-- An actual acyclic strict refinement equalizes the components of two
different arrows. The underlying refined maps still have different labels. -/
theorem moving_marked_component_equalizer :
    ∃ (a b : Marked source) (f g : a ⟶ b) (c : Marked source) (r : c ⟶ a),
      StrictLocalAcyclic J r.hom.left.hom.left ∧
        (r ≫ f).hom.left.hom.left ≠ (r ≫ g).hom.left.hom.left ∧
        (markedToComponents source).map (r ≫ f) = (markedToComponents source).map (r ≫ g) := by
  obtain ⟨a, b, f, g, hfg⟩ := movingArrows
  obtain ⟨w, t, ht, hcomp⟩ := exists_acyclic_component_equalizer f.hom.left g.hom.left
  let c := marked (t ≫ mark a) (ht.comp a.property)
  let r : c ⟶ a := ObjectProperty.homMk (Over.homMk t rfl)
  refine ⟨a, b, f, g, c, r, ht, ?_, ?_⟩
  · exact fun e ↦ hfg (cancel_acyclic_bot ht e)
  · apply Over.OverMorphism.ext
    exact hcomp


/-- The actual free-vertex simplex coordinates retain the distinct strict
representatives on the moving marked family. -/
theorem moving_marked_sphere_coordinates :
    ∃ (a b : Marked source) (f g : a ⟶ b)
      (G : Siteᵒᵖ ⥤ SSet) (v : source.obj.left ⟶ G) (z : SphereMaps 0 (mark b).hom.left v),
      (sphereRepresentative (mark a).hom.left v (markedPullback f z)).map ≠
        (sphereRepresentative (mark a).hom.left v (markedPullback g z)).map := by
  obtain ⟨a, b, f, g, G, v, z, hne⟩ := moving_marked_pullback
  exact ⟨a, b, f, g, G, v, z, fun e =>
    hne ((sphereRepresentative (mark a).hom.left v).injective (RelativeMorphism.ext e))⟩


end

end HigherToposTheory.VerdierMarkedSourceExample
