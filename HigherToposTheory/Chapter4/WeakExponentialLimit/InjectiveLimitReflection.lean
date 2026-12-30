module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveConeComparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveConeComparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.EnrichedChunkPathObject
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Reflecting limits along the bifibrant nerve

For the conclusion of HTT A.3.6.15 (p. 902), compare the given cone to
one with apex a cofibrant replacement of the ordinary limit. The comparison
is an actual edge over the fixed diagram. Both cones are final there, so its
projection is invertible. Reflect this on the ordinary comparison arrow.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [EnrichedOrdinaryCategory SSet.{u} M]

section Reflection

open CategoryTheory.MonoidalCategory CartesianMonoidalCategory SimplicialComponents

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

private def downComponent (K : SSet.{u}) :
    π₀ ((SSet.uliftFunctor.{u+1,u}).obj K) → π₀ K :=
  π₀.lift (fun x ↦ π₀.mk x.down) (fun _ _ e ↦
    π₀.sound (Edge.mk e.edge.down
      (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))

private theorem localized_map_eq (T : EnrichedModelTensors SSet.{u} M)
    {X Y : BifibrantObject M} (f g : X ⟶ Y)
    (h : (toBifibrantComponents.{u,u+1,u,0} M).map f =
      (toBifibrantComponents.{u,u+1,u,0} M).map g) :
    (weakEquivalences M).Q.map f.hom = (weakEquivalences M).Q.map g.hom := by
  let := sset_cofibrant (𝟙_ SSet.{u})
  have hp : π₀.mk (pointVertex M f.hom) = π₀.mk (pointVertex M g.hom) :=
    congrArg (downComponent (X.obj ⟶[SSet.{u}] Y.obj)) h
  let L := simplicialGeometricWeakEquivalences.Q
  have he := congrArg (localizedSimplexEquiv L ⦋0⦌ _) hp
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))
  have vertex (a : X.obj ⟶ Y.obj) :
      SSet.yonedaEquiv.symm (pointVertex M a) = e.hom ≫ eHomEquiv SSet.{u} a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex, vertex, vertex,
    Functor.map_comp, Functor.map_comp] at he
  apply (T.unitLocalizedHomEquiv X.obj Y.obj).injective
  rw [T.unitLocalizedHomEquiv_map, T.unitLocalizedHomEquiv_map]
  exact (cancel_epi (L.map e.hom)).1 he

private theorem components_map_surjective {X Y : BifibrantObject M}
    (a : (toBifibrantComponents.{u,u+1,u,0} M).obj X ⟶
      (toBifibrantComponents.{u,u+1,u,0} M).obj Y) :
    ∃ f : X ⟶ Y, (toBifibrantComponents.{u,u+1,u,0} M).map f = a := by
  obtain ⟨v, rfl⟩ := homMk_surjective
    (C := bifibrantSimplicialCategory.{u,u+1,u,0} M) (ULift.up X) (ULift.up Y) a
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))
  let f : X.obj ⟶ Y.obj := (eHomEquiv SSet.{u}).symm (e.inv ≫ SSet.yonedaEquiv.symm v.down)
  have h : pointVertex M f = v.down := by
    unfold pointVertex f
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (e.hom ≫ e.inv ≫ SSet.yonedaEquiv.symm v.down) = _
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  exact ⟨ObjectProperty.homMk f, congrArg homMk (congrArg ULift.up h)⟩

private theorem weakEquivalence_of_isIso_bifibrantEdge (hM : IsSimplicialModelCategory.{u} M)
    {X Y : BifibrantObject M} (f : X ⟶ Y)
    (hf : IsIso (HomotopyCategory.homMk (Edge.mk' (bifibrantEdge f)))) :
    WeakEquivalence f.hom := by
  obtain ⟨T, hT⟩ := hM
  let E := T.enrichedModelTensors hT
  let := bifibrant_hom_kan.{u,u+1,u,0} M E
  have h := (EnrichedChunkPathObject.coherentNerveEdgeEquiv_isIso_iff
    (bifibrantCoherentEdge f)).1 (by
      dsimp only [bifibrantCoherentEdge]
      rwa [Equiv.apply_symm_apply])
  rw [coherentNerveEdgeEquiv_bifibrantCoherentEdge] at h
  let H := toBifibrantComponents.{u,u+1,u,0} M
  change IsIso (H.map f) at h
  obtain ⟨g, hg⟩ := components_map_surjective (inv (H.map f))
  let L := (weakEquivalences M).Q
  apply (weakEquivalence_iff_localization_isIso _).2
  refine ⟨L.map g.hom, ?_, ?_⟩
  · rw [← Functor.map_comp, ← L.map_id]
    apply localized_map_eq E (f ≫ g) (𝟙 X)
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← L.map_id]
    apply localized_map_eq E (g ≫ f) (𝟙 Y)
    rw [Functor.map_comp, hg, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

end Reflection
section

variable [IsLocallyPresentable.{u} M] {I G : MorphismProperty M}
  [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

set_option backward.isDefEq.respectTransparency false in
/-- The coherent edge of an original arrow is invertible exactly for weak
 equivalences. Reflection on bifibrant objects suffices by the two natural
 weak equivalences of the replacement zigzag. -/
theorem bifibrantRealization_isIso_iff (hM : IsSimplicialModelCategory.{u} M)
    {X Y : M} (f : X ⟶ Y) :
    IsIso (HomotopyCategory.homMk (Edge.mk' ((bifibrantRealization hI hG).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f := by
  refine ⟨fun hf ↦ ?_, bifibrantRealization_inverts hI hG hM f⟩
  rw [bifibrantRealization, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁] at hf
  let : WeakEquivalence ((cofReplacement hI ⋙ fibReplacement hG).map f) :=
    weakEquivalence_of_isIso_bifibrantEdge hM ((bifibrantReplacement hI hG).map f) hf
  let := (fibInclusion_trivial hI hG X).2
  let := (fibInclusion_trivial hI hG Y).2
  let := weakEquivalence_of_postcomp_of_fac ((fibInclusion hI hG).naturality f)
  let := (cofProjection_trivial hI X).2
  let := (cofProjection_trivial hI Y).2
  exact weakEquivalence_of_precomp_of_fac ((cofProjection hI).naturality f).symm

end

/-- A cone edge is a simplex of the overcategory. If both endpoints are
final there, its projection to the apex is invertible. -/
private theorem isIso_limit_apex_edge {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialJoin Δ[1] K ⟶ C)
    (h : ∀ i : Fin 2, IsLimitDiagram
      (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ q)) :
    IsIso (HomotopyCategory.homMk (Edge.mk'
      (SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ q)))) := by
  let b := simplicialJoinInr Δ[1] K ≫ q
  let a := (simplicialOvercategoryHomEquiv b Δ[1]).symm ⟨q, rfl⟩
  have ha : (simplicialOvercategoryHomEquiv b Δ[1] a).val = q := by
    rw [show a = _ from rfl, Equiv.apply_symm_apply]
  have final {p : K ⟶ C} (v : (simplicialOvercategory p) _⦋0⦌)
      (hv : IsLimitDiagram (simplicialOvercategoryVertexEquiv p v).val) :
      SimplicialMap.IsHFinal v := by
    obtain ⟨⟨c, rfl⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv p).symm.surjective v
    rw [Equiv.apply_symm_apply] at hv
    exact (isLimitDiagram_iff_isHFinal c).1 hv
  have ht (i : Fin 2) : Nonempty (IsTerminal (HomotopyCategory.mk
      ((simplicialOvercategory b).δ i (SSet.yonedaEquiv a)))) := by
    apply SimplicialMap.IsHFinal.isTerminal_homotopyCategory
    apply final
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, ha]
    exact h i
  obtain ⟨hs⟩ := ht 1
  obtain ⟨ht'⟩ := ht 0
  let e := Edge.mk' (SSet.yonedaEquiv a)
  let := isIso_of_isTerminal hs ht' (HomotopyCategory.homMk e)
  rw [← ha, ← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp]
  have aux {x y : C _⦋0⦌} (d : Edge x y) : IsIso (HomotopyCategory.homMk d) →
      IsIso (HomotopyCategory.homMk (Edge.mk' d.edge)) := by
    obtain ⟨s, rfl, rfl⟩ := d
    exact id
  apply aux (e.map (simplicialOvercategoryProjection b))
  exact (SSet.mapHomotopyCategory (simplicialOvercategoryProjection b)).map_isIso
    (HomotopyCategory.homMk e)

section ConeEdge

set_option backward.isDefEq.respectTransparency false

variable {K E : Type u} [SmallCategory K] [SmallCategory E] {F : K ⥤ E}

/-- Evaluate all cones simultaneously, using the legs for crossing arrows. -/
private def evaluateCone (F : K ⥤ E) : Cone F ⋆ K ⥤ E :=
  Join.mkFunctor (Cone.forget F) F
    { app := fun p ↦ p.1.π.app p.2
      naturality := by
        rintro ⟨c, i⟩ ⟨d, j⟩ ⟨a, f⟩
        change a.hom ≫ d.π.app j = c.π.app i ≫ F.map f
        rw [a.w, c.w] }

private def conePointChart (K : Type u) [SmallCategory K] :
    simplicialJoin Δ[0] (nerve K) ⟶ nerve (Join (ULift.{u} (Fin 1)) K) :=
  (ordinaryLeftConeIso K).inv

private def pointConeNerve (c : Cone F) : simplicialJoin Δ[0] (nerve K) ⟶ nerve E :=
  conePointChart K ≫ nerveMap (ordinaryLeftConeExtension c)

private def compareConeNerve {c d : Cone F} (a : c ⟶ d) :
    simplicialJoin Δ[1] (nerve K) ⟶ nerve E :=
  simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ a) ×ₘ 𝟙 (nerve K)) ≫
    (nerveJoinIso (Cone F) K).inv ≫ nerveMap (evaluateCone F)

private theorem compareConeNerve_apex {c d : Cone F} (a : c ⟶ d) :
    SSet.yonedaEquiv (simplicialJoinInl Δ[1] (nerve K) ≫ compareConeNerve a) =
      ComposableArrows.mk₁ a.hom := by
  rw [compareConeNerve, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _)]
  erw [nerveJoinIso_inl, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  exact nerveMap_app_mk₁ (Cone.forget F) a

private theorem compareConeNerve_end {c d : Cone F} (a : c ⟶ d) (i : Fin 2) (t : Cone F)
    (h : (nerve (Cone F)).δ i (ComposableArrows.mk₁ a) = nerveEquiv.symm t) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (nerve K)) ≫ compareConeNerve a =
      pointConeNerve t := by
  let H := (Functor.const (ULift.{u} (Fin 1))).obj t
  have e : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ a) =
      (stdSimplex.isoNerve 0).hom ≫ nerveMap H := by
    erw [stdSimplex.δ_comp_yonedaEquiv_symm, h]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  have hn := nerveJoinIso_naturality H (𝟭 K)
  rw [show nerveMap (𝟭 K) = 𝟙 (nerve K) by rfl] at hn
  have hn' : simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve K)) ≫
      (nerveJoinIso (Cone F) K).inv = (nerveJoinIso _ _).inv ≫ nerveMap (Join.mapPair H (𝟭 K)) := by
    erw [Iso.eq_inv_comp, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have step : (stdSimplex.δ i ×ₘ 𝟙 (nerve K)) ≫
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ a) ×ₘ 𝟙 (nerve K)) =
      ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve K)) ≫ (nerveMap H ×ₘ 𝟙 (nerve K)) :=
    congrArg (fun f ↦ f ×ₘ (𝟙 (nerve K) ≫ 𝟙 (nerve K))) e
  rw [compareConeNerve, ← Category.assoc, ← Functor.map_comp, step, Functor.map_comp,
    Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (nerveMap H ×ₘ _)), hn',
    Category.assoc]
  unfold pointConeNerve conePointChart ordinaryLeftConeIso
  rw [Iso.trans_inv, Category.assoc]
  have hfun : Join.mapPair H (𝟭 K) ⋙ evaluateCone F = ordinaryLeftConeExtension t := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
    cases x <;> cases y <;> cases f <;>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  rw [nerveMap_comp_nerveMap, hfun]
  rfl

private theorem isIso_comparison {C : SSet.{u}} [C.Quasicategory] (r : nerve E ⟶ C)
    {c d : Cone F} (a : c ⟶ d) (hc : IsLimitDiagram (pointConeNerve c ≫ r))
    (hd : IsLimitDiagram (pointConeNerve d ≫ r)) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (r.app _ (ComposableArrows.mk₁ a.hom)))) := by
  have he : ∀ i : Fin 2, IsLimitDiagram
      (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (nerve K)) ≫ compareConeNerve a ≫ r) := by
    intro i
    rw [← Category.assoc]
    fin_cases i
    · rw [compareConeNerve_end a _ d (ComposableArrows.ext₀ rfl)]
      exact hd
    · rw [compareConeNerve_end a _ c (ComposableArrows.ext₀ rfl)]
      exact hc
  have h := isIso_limit_apex_edge _ he
  rwa [← Category.assoc, SSet.yonedaEquiv_comp, compareConeNerve_apex] at h

end ConeEdge

variable {J : Type u} [PartialOrder J]

private abbrev big (J : Type u) [PartialOrder J] := (Raised.{u,u+1} J)ᵒᵖ

private def lowerJoin (J : Type u) [PartialOrder J] :
    Join (ULift.{u+1} (Fin 1)) (big J) ⥤ LeftIndex J :=
  Join.mapPair ((Functor.const _).obj (ULift.up 0)) lower.{u,u+1}.op

private def lowerJoinNerve (J : Type u) [PartialOrder J] :
    nerve (Join (ULift.{u+1} (Fin 1)) (big J)) ⟶
      (SSet.uliftFunctor.{u+1,u}).obj (nerve (LeftIndex J)) where
  app _ := ↾fun σ ↦ ULift.up (σ ⋙ lowerJoin J)
  naturality _ _ _ := rfl

private def raisedBaseIso (J : Type u) [PartialOrder J] :
    nerve (big J) ≅ (SSet.uliftFunctor.{u+1,u}).obj (nerve Jᵒᵖ) :=
  nerveOpIso _ ≪≫ raisedOppositeNerveIso J

private theorem pointConeChart_eq (J : Type u) [PartialOrder J] :
    conePointChart (big J) ≫ lowerJoinNerve J =
      simplicialLeftConeFunctor.map (raisedBaseIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv := by
  apply leftConeNerve_ext
  intro z
  let K := big J
  rcases simplicialJoin_vertex_mem_range Δ[0] (nerve K) z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have h : simplicialLeftConePoint.app (nerve K) ≫ conePointChart K =
        (stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft (ULift.{u+1} (Fin 1)) K) := by
      change simplicialJoinInl Δ[0] (nerve K) ≫
        (simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve K)) ≫ _) = _
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      exact congrArg ((stdSimplex.isoNerve 0).hom ≫ ·) (nerveJoinIso_inl _ _)
    change (simplicialLeftConePoint.app (nerve K) ≫ conePointChart K ≫ lowerJoinNerve J).app _ x =
      (simplicialLeftConePoint.app (nerve K) ≫ simplicialLeftConeFunctor.map
        (raisedBaseIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv).app _ x
    erw [← Category.assoc (simplicialLeftConePoint.app (nerve K)) (conePointChart K)
      (lowerJoinNerve J), h, ← Category.assoc (simplicialLeftConePoint.app _),
      ← simplicialLeftConePoint.naturality, Category.assoc (((Functor.const SSet).obj Δ[0]).map _),
      liftedLeftConeIso_apex]
    exact ULift.ext (ComposableArrows.ext₀ (congrArg (Join.left (D := Jᵒᵖ)) (Subsingleton.elim _ _)))
  · change (simplicialLeftConeDiagram.app (nerve K) ≫ (ordinaryLeftConeIso K).inv ≫
      lowerJoinNerve J).app _ x = (simplicialLeftConeDiagram.app (nerve K) ≫
        simplicialLeftConeFunctor.map (raisedBaseIso J).hom ≫ (liftedLeftConeIso Jᵒᵖ).inv).app _ x
    rw [← Category.assoc (simplicialLeftConeDiagram.app _) (simplicialLeftConeFunctor.map _),
      ← simplicialLeftConeDiagram.naturality, Category.assoc, ← liftedLeftConeIso_base,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, ← ordinaryLeftConeIso_base,
      Category.assoc, Iso.hom_inv_id_assoc, raisedBaseIso, raisedOppositeNerveIso, Iso.trans_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    exact ULift.ext (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem pointConeNerve_bifibrant {F : Jᵒᵖ ⥤ BifibrantObject M} (c : Cone F) :
    pointConeNerve (((liftedBifibrantOrdinary M).mapCone c).whisker lower.{u,u+1}.op) ≫
      ordinaryToSimplicialNerve (BifibrantOrdinary M) =
    simplicialLeftConeFunctor.map (raisedBaseIso J).hom ≫ bifibrantConeNerve c := by
  let d := (liftedBifibrantOrdinary M).mapCone c
  have h : ordinaryLeftConeExtension.{u+1,u+1} (d.whisker lower.{u,u+1}.op) =
      lowerJoin J ⋙ ordinaryLeftConeExtension.{u,u+1} d := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
    cases x <;> cases y <;> cases f <;>
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl
  rw [pointConeNerve, h, bifibrantConeNerve, strictConeNerve,
    ← Category.assoc (simplicialLeftConeFunctor.map _), ← pointConeChart_eq, Category.assoc,
    Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual arrow of apexes of a morphism of strict cones on the same
bifibrant diagram is a weak equivalence if both nerve cones are limiting. -/
theorem weakEquivalence_of_bifibrantConeNerve_limits (hM : IsSimplicialModelCategory.{u} M)
    {F : Jᵒᵖ ⥤ BifibrantObject M} {c d : Cone F} (a : c ⟶ d)
    (hc : IsLimitDiagram (bifibrantConeNerve c)) (hd : IsLimitDiagram (bifibrantConeNerve d)) :
    WeakEquivalence a.hom.hom := by
  let : (modelBifibrantNerve.{u,u+1,u} M).Quasicategory :=
    bifibrantNerve_quasicategory.{u,u+1,u,0} M hM
  let L := liftedBifibrantOrdinary M
  let b : (L.mapCone c).whisker lower.{u,u+1}.op ⟶ (L.mapCone d).whisker lower.{u,u+1}.op :=
    { hom := L.map a.hom
      w := fun j ↦ (L.map_comp _ _).symm.trans (congrArg L.map (a.w _)) }
  apply weakEquivalence_of_isIso_bifibrantEdge hM
  refine isIso_comparison (C := modelBifibrantNerve.{u,u+1,u} M)
    (ordinaryToSimplicialNerve (BifibrantOrdinary M)) b ?_ ?_
  · rw [pointConeNerve_bifibrant]
    exact (isLimitDiagram_iff_of_iso (raisedBaseIso J) _).1 hc
  · rw [pointConeNerve_bifibrant]
    exact (isLimitDiagram_iff_of_iso (raisedBaseIso J) _).1 hd

omit [EnrichedOrdinaryCategory SSet.{u} M] in
private theorem fibrant_limit_of_injective {K : Type u} [SmallCategory K]
    {F : K ⥤ M} [HasLimit F] (hF : IsInjectivelyFibrant F) : IsFibrant (limit F) := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  refine ⟨fun {f _} _ ↦ ?_⟩
  let T := Functor.isTerminalConst K (terminalIsTerminal (C := M))
  let D : M ⥤ K ⥤ M := Functor.const K
  let : HasLiftingProperty (D.map i) (T.from F) := hF _ ⟨fun _ ↦ hi.1, fun _ ↦ hi.2⟩
  let sq : CommSq (D.map f ≫ (limit.cone F).π) (D.map i) (T.from F) (T.from (D.obj Y)) :=
    ⟨T.hom_ext _ _⟩
  refine ⟨⟨{ l := limit.lift F ⟨Y, sq.lift⟩, fac_right := terminal.hom_ext _ _, fac_left := ?_ }⟩⟩
  apply limit.hom_ext
  intro j
  rw [Category.assoc, limit.lift_π]
  exact NatTrans.congr_app sq.fac_left j

omit [EnrichedOrdinaryCategory SSet.{u} M] in
private theorem homotopyLimit_of_lift {K : Type u} [SmallCategory K] [HasLimitsOfShape K M]
    {F : K ⥤ M} (hF : IsInjectivelyFibrant F) (c : Cone F) (h : WeakEquivalence (limit.lift F c)) :
    IsHomotopyLimit c := by
  let R : InjectiveFibrantReplacement F :=
    ⟨F, 𝟙 F, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), hF⟩
  have e : R.comparison c = limit.lift F c := by
    apply limit.hom_ext
    intro j
    simp [R, InjectiveFibrantReplacement.comparison, Cone.postcompose]
  exact ⟨R, e.symm ▸ h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The forward recognition test already implies reflection. Lift the actual
comparison map to a cofibrant replacement of the ordinary limit and compare
these two cones over the fixed diagram. -/
theorem strictLimitReflection_of_injectiveLimitNerveTest
    (hM : IsSimplicialModelCategory.{u} M)
    (test : OriginalModelSmallColimits.InjectiveLimitNerveTest M) : StrictLimitReflection M := by
  intro K _ _ F hF h c hc hc'
  let := fibrant_limit_of_injective hF
  let d := factorizationData (cofibrations M) (trivialFibrations M) (initial.to (limit F))
  obtain ⟨hp, hw⟩ := (mem_trivialFibrations_iff _).1 d.hp
  let t := (limit.cone F).extend d.p
  have ht : IsCofibrant t.pt ∧ IsFibrant t.pt :=
    ⟨(isCofibrant_iff_of_isInitial d.i initialIsInitial).2 ((cofibration_iff _).2 d.hi),
      isFibrant_of_fibration d.p⟩
  have e : limit.lift F t = d.p := limit.hom_ext fun j ↦ limit.lift_π t j
  have ht' := test _ F hF h t ht (homotopyLimit_of_lift hF t (e.symm ▸ hw))
  let := hc.1
  let sq : CommSq (initial.to d.Z) (initial.to c.pt) d.p (limit.lift F c) :=
    ⟨initial.hom_ext _ _⟩
  let a : pointwiseBifibrantCone h c hc ⟶ pointwiseBifibrantCone h t ht :=
    { hom := ObjectProperty.homMk sq.lift
      w := fun j ↦ ObjectProperty.hom_ext _ (by
        change sq.lift ≫ d.p ≫ limit.π F j = c.π.app j
        rw [← Category.assoc, sq.fac_right, limit.lift_π]) }
  have ha : WeakEquivalence sq.lift := weakEquivalence_of_bifibrantConeNerve_limits hM a hc' ht'
  apply homotopyLimit_of_lift hF
  rw [← sq.fac_right]
  infer_instance

variable [IsLocallyPresentable.{u} M]
  {I G : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)

/-- The two forward recognition tests used for HTT 4.2.4.8 suffice for the
presentation used in HTT A.3.6.15, including its contravariant conclusion. -/
theorem ModelPresentation.of_nerveTests
    (hM : IsSimplicialModelCategory.{u} M)
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest M)
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest M) :
    ModelPresentation.{u,u+1,u,u} (bifibrantRealization hI hG) :=
  ModelPresentation.of_projectiveColimitNerveTest hI hG hM colimTest
    (fun _ _ _ _ ↦ weakEquivalence_lift_of_strictLimitReflection hI hG hM
      (strictLimitReflection_of_injectiveLimitNerveTest hM limTest))

/-- Supply the cone-transfer argument of `isHomotopyLimit_of_coherentPresentation`
for the original pair of diagrams. -/
theorem ModelConeTransfer.of_nerveTests
    (hM : IsSimplicialModelCategory.{u} M)
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest M)
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest M)
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    (d : ModelDiagram A M) : ModelConeTransfer.{u,u+1,u,u} d (bifibrantRealization hI hG) :=
  (ModelPresentation.of_nerveTests hI hG hM colimTest limTest).transfer d

end

end HigherToposTheory.WeakExponentialLimit
