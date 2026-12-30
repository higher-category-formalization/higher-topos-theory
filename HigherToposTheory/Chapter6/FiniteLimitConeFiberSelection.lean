module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
public import HigherToposTheory.Chapter6.FiniteLimitCoconeSelection
import all HigherToposTheory.Chapter6.FiniteLimitCoconeSelection
import all HigherToposTheory.Chapter6.CatInfinityLexCocone
import all HigherToposTheory.Chapter2.RelativeCones
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Exactness selection on an ambient colimit cocone

A vertex in the strict cone fiber extends the actual cone to a fixed target.
When restricted to the original diagram it lifts to Cat∞ˡᵉˣ precisely when
its actual map of apices has the stagewise finite-limit property.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberVertexEquiv
  cylinderMappingFiberHomEquiv cylinderMappingFiberHomEquiv_naturality cylinderToPrefixJoin
  cylinderToPrefixJoin_stdSimplex cylinderToPrefixPointJoin_zero_comp_std prefixPointJoinStdIso vertexEdge_edge_eq
  componentSubcomplex prefixPointOrdinalIso)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

variable {X : SSet.{u}}

private theorem unitHomEquiv_symm_yonedaEquiv (g : (Δ[0] : SSet.{u}) ⟶ X) :
    (SSet.unitHomEquiv X).symm (SSet.yonedaEquiv g) = stdSimplex.isTerminalObj₀.from _ ≫ g := by
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a vertex, the thin point-fiber comparison reads the mixed edge of
the original joined cone. -/
theorem thinPointFiberCylinder_vertex (x y : X _⦋0⦌)
    (g : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber (SSet.const x) (SSet.const y)) :
    let v := SSet.yonedaEquiv (g ≫ thinPointFiberCylinder x y)
    SSet.yonedaEquiv.symm (cylinderMappingFiberVertexEquiv x y v).edge =
      (prefixPointJoinStdIso 0).inv ≫ fiberCone (SSet.const x) (SSet.const y) g := by
  dsimp only
  rw [vertexEdge_edge_eq, Equiv.symm_apply_apply, unitHomEquiv_symm_yonedaEquiv,
    ← Category.assoc, cylinderMappingFiberHomEquiv_naturality, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← cylinderMappingFiberHomEquiv_naturality, thinPointFiberCylinder_probe,
    cylinderToPrefixJoin_stdSimplex]
  have h := cylinderToPrefixPointJoin_zero_comp_std.{u}
  have h' : LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin 0 =
      fst (Δ[1] : SSet.{u}) Δ[0] ≫ (prefixPointJoinStdIso 0).inv := by
    apply (cancel_mono (prefixPointJoinStdIso 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [prefixPointJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [SimplexCategory.eq_id_of_mono (prefixPointOrdinalIso 0).hom]
    have hi : (SSet.stdSimplex.{u}).map (𝟙 (AugmentedSimplexCategory.tensorObjOf ⦋0⦌ ⦋0⦌)) = 𝟙 _ :=
      SSet.stdSimplex.map_id _
    rw [hi]
    exact (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans h)
  rw [h']
  simp only [Category.assoc, whiskerLeft_fst_assoc, rightUnitor_inv_fst_assoc]

private theorem edgeEquiv_transportTarget {C E' E : SmallQuasicategory.{u}}
    (hx : E' = E) (g : C.val ⟶ E'.val) :
    ((catInfinity.edgeEquiv C E').symm g).val =
      ((catInfinity.edgeEquiv C E).symm (g ≫ eqToHom (congrArg (fun A : SmallQuasicategory.{u} ↦ A.val) hx))).val := by
  subst E
  simp only [eqToHom_refl, Category.comp_id]

private theorem catCylinderPredicate_on_apex {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u}) (E : SmallQuasicategory.{u})
    (v : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategoryFiber c
      (SSet.const (catInfinity.vertexEquiv.symm E)))
    (P : ((coconeApex c).val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    let y := catInfinity.vertexEquiv.symm E
    let b := fiberCone c (SSet.const y) v
    let hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c :=
      (simplicialUndercategoryFiberHomEquiv c (SSet.const y) Δ[0] v).property.1
    let hApex : simplicialRightConePoint.app J ≫ c = SSet.const (catInfinity.vertexEquiv.symm (coconeApex c)) := by
      rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    let hE : coconeApex b = E := by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ b)) = _
      rw [(simplicialUndercategoryFiberHomEquiv c _ Δ[0] v).property.2, SSet.comp_const,
        SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    catCylinderComponentPredicate (coconeApex c) E P hP (π₀.mk (SSet.yonedaEquiv
      (v ≫ restrictFiber c (simplicialRightConePoint.app J) hApex (SSet.const y) ≫
        thinPointFiberCylinder _ y))) ↔
      P (extendedApexFunctor c b hb ≫ eqToHom (congrArg (fun A : SmallQuasicategory.{u} ↦ A.val) hE)) := by
  dsimp only
  rw [catCylinderComponentPredicate_mk]
  apply iff_of_eq
  apply congrArg P
  apply (catInfinity.edgeEquiv (coconeApex c) E).symm.injective
  apply Subtype.ext
  rw [← yonedaEdge_eq_catEdgeFunctor, ← Category.assoc, thinPointFiberCylinder_vertex,
    fiberCone_restrict]
  have hx : coconeApex (fiberCone c (SSet.const (catInfinity.vertexEquiv.symm E)) v) = E := by
    have he := (simplicialUndercategoryFiberHomEquiv c (SSet.const (catInfinity.vertexEquiv.symm E)) Δ[0] v).property.2
    have he' := he.trans (SSet.comp_const _ _)
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app (simplicialRightCone J) ≫ _)) = _
    exact (congrArg (fun a : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u} ↦
      catInfinity.vertexEquiv (SSet.yonedaEquiv a)) he').trans (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  have hLeg := coconeLeg_apex_eq_edgeEquiv c (fiberCone c (SSet.const (catInfinity.vertexEquiv.symm E)) v)
    (simplicialUndercategoryFiberHomEquiv c _ Δ[0] v).property.1
  change (coconeLeg _ (simplicialRightConePoint.app J)) = _
  exact hLeg.trans (edgeEquiv_transportTarget hx _)


abbrev catLex := (catInfinityLex.{u} : SSet.{u+1})

/-- The named ambient version of a strict left-exact cocone fiber. -/
def ambientLexFiberInclusion {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hw : y ≫ catInfinityLex.{u}.ι = w) :
    simplicialUndercategoryFiber p y ⟶
      simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) w :=
  catInfinityLexConeFiberComparison p y ≫ eqToHom (congrArg
    (fun z ↦ simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) z) hw)

instance mono_ambientLexFiberInclusion {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hw : y ≫ catInfinityLex.{u}.ι = w) :
    Mono (ambientLexFiberInclusion p y hw) := by
  subst w
  simpa only [ambientLexFiberInclusion, eqToHom_refl, Category.comp_id] using
    (show Mono (catInfinityLexConeFiberComparison p y) by infer_instance)

theorem range_ambientLexFiberInclusion {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hw : y ≫ catInfinityLex.{u}.ι = w) :
    Subcomplex.range (ambientLexFiberInclusion p y hw) = fullVertexImage (ambientLexFiberInclusion p y hw) := by
  subst w
  simpa only [ambientLexFiberInclusion, eqToHom_refl, Category.comp_id] using
    range_catInfinityLexConeFiberComparison p y

theorem fiberCone_ambientLexFiberInclusion {J T : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hw : y ≫ catInfinityLex.{u}.ι = w) (g : T ⟶ simplicialUndercategoryFiber p y) :
    fiberCone (p ≫ catInfinityLex.{u}.ι) w (g ≫ ambientLexFiberInclusion p y hw) =
      fiberCone p y g ≫ catInfinityLex.{u}.ι := by
  subst w
  simp only [ambientLexFiberInclusion, eqToHom_refl, Category.comp_id]
  exact coneFiberHomEquiv_postcomp p y g

set_option backward.isDefEq.respectTransparency false in
/-- A vertex of an ambient strict fiber lifts exactly when every original
mixed leg of the corresponding cone is left exact. -/
theorem mem_range_ambientLexFiberInclusion_iff {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hw : y ≫ catInfinityLex.{u}.ι = w)
    (g : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategoryFiber (p ≫ catInfinityLex.{u}.ι) w) :
    SSet.yonedaEquiv g ∈ Set.range ((ambientLexFiberInclusion p y hw).app (op ⦋0⦌)) ↔
      ∀ j : (Δ[0] : SSet.{u+1}) ⟶ J,
        PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (coconeLeg (fiberCone _ w g) j)) := by
  let c := (simplicialUndercategoryFiberHomEquiv (p ≫ catInfinityLex.{u}.ι) w Δ[0]) g
  constructor
  · rintro ⟨v, hv⟩
    have hg : SSet.yonedaEquiv.symm v ≫ ambientLexFiberInclusion p y hw = g := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hv
    have ht := fiberCone_ambientLexFiberInclusion p y hw (SSet.yonedaEquiv.symm v)
    rw [hg] at ht
    intro j
    have hLeg := congrArg (fun d : simplicialRightCone J ⟶ catInfinity.{u} ↦ coconeLeg d j) ht
    let z : simplicialRightCone J ⟶ catLex := fiberCone p y (SSet.yonedaEquiv.symm v)
    have he := ((factorsThrough_catInfinityLex_iff (z ≫ catInfinityLex.{u}.ι)).1 ⟨z, rfl⟩).2
      (coconeLeg (𝟙 (simplicialRightCone J)) j)
    have he' : coconeLeg (z ≫ catInfinityLex.{u}.ι) j =
        coconeLeg (𝟙 (simplicialRightCone J)) j ≫ z ≫ catInfinityLex.{u}.ι := by
      unfold coconeLeg
      simp only [Category.assoc]
      rw [show 𝟙 (simplicialRightCone J) ≫ z ≫ catInfinityLex.{u}.ι = z ≫ catInfinityLex.{u}.ι from
        Category.id_comp _]
    exact (congrArg (fun e ↦ PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor e))
      (hLeg.trans he')).mpr he
  · intro h
    have hApex : AdmitsFiniteColimits (coconeApex c.val).val.op := by
      have hv := ((factorsThrough_catInfinityLex_iff (y ≫ catInfinityLex.{u}.ι)).1 ⟨y, rfl⟩).1 (𝟙 _)
      simp only [Category.id_comp] at hv
      change AdmitsFiniteColimits (catInfinity.vertexEquiv (SSet.yonedaEquiv
        (simplicialJoinInr J Δ[0] ≫ c.val))).val.op
      rw [c.property.2, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
        Category.id_comp, ← hw]
      exact hv
    obtain ⟨z, hz₀, hz⟩ := exists_catInfinityLexCocone p c.val c.property.1 hApex h
    have hz₁ : simplicialRightConePoint.app J ≫ z = stdSimplex.isTerminalObj₀.from Δ[0] ≫ y := by
      apply (cancel_mono catInfinityLex.{u}.ι).1
      rw [Category.assoc, hz, Category.assoc, hw]
      exact c.property.2
    let t := (simplicialUndercategoryFiberHomEquiv p y Δ[0]).symm ⟨z, hz₀, hz₁⟩
    have ht : t ≫ ambientLexFiberInclusion p y hw = g := by
      apply (simplicialUndercategoryFiberHomEquiv (p ≫ catInfinityLex.{u}.ι) w Δ[0]).injective
      apply Subtype.ext
      change fiberCone (p ≫ catInfinityLex.{u}.ι) w (t ≫ ambientLexFiberInclusion p y hw) = c.val
      rw [fiberCone_ambientLexFiberInclusion]
      dsimp only [t, fiberCone]
      rw [Equiv.apply_symm_apply]
      exact hz
    exact ⟨SSet.yonedaEquiv t, by rw [← SSet.yonedaEquiv_comp, ht]⟩


abbrev cylinderFrom (C E : SmallQuasicategory.{u}) :=
  cylinderMappingFiber (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E)

theorem conePoint_eq_const {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ catInfinity.{u}) :
    simplicialRightConePoint.app J ≫ c = SSet.const (catInfinity.vertexEquiv.symm (coconeApex c)) := by
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- Restriction to the actual apex followed by the comparison with cylinders. -/
def coneApexCylinderMap {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ catInfinity.{u})
    (E : SmallQuasicategory.{u}) :
    simplicialUndercategoryFiber c (SSet.const (catInfinity.vertexEquiv.symm E)) ⟶
      cylinderFrom (coconeApex c) E :=
  restrictFiber c (simplicialRightConePoint.app J) (conePoint_eq_const c) (SSet.const _) ≫
    thinPointFiberCylinder _ _

theorem geometricWeakEquivalence_coneApexCylinderMap {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u}) (E : SmallQuasicategory.{u}) :
    simplicialGeometricWeakEquivalences (coneApexCylinderMap c E) := by
  apply simplicialGeometricWeakEquivalences.comp_mem
  · apply simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    apply trivialKanFibrations_restrictFiber
    exact isRightAnodyne_simplicialRightConePoint J
  · exact geometricWeakEquivalence_thinPointFiberCylinder _ _

/-- The original property of maps out of the ambient colimit apex. -/
abbrev stagewiseExact {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ catInfinity.{u})
    (E : SmallQuasicategory.{u}) (G : (coconeApex c).val ⟶ E.val) :=
  ∀ j : J _⦋0⦌, PreservesFiniteLimitDiagrams (coconeLegFunctor c j ≫ G)

theorem leftExact_homotopyInvariant {D E : SmallQuasicategory.{u}} {f g : D.val ⟶ E.val}
    (h : AreHomotopic f g) : PreservesFiniteLimitDiagrams f ↔ PreservesFiniteLimitDiagrams g := by
  let : E.val.Quasicategory := E.property
  exact ⟨fun hf ↦ hf.of_areHomotopic h, fun hg ↦ hg.of_areHomotopic h.symm⟩

theorem stagewiseExact_homotopyInvariant {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ catInfinity.{u})
    {E : SmallQuasicategory.{u}} {f g : (coconeApex c).val ⟶ E.val} (h : AreHomotopic f g) :
    stagewiseExact c E f ↔ stagewiseExact c E g := by
  let : E.val.Quasicategory := E.property
  exact ⟨fun hf j ↦ (hf j).of_areHomotopic (h.comp_left _),
    fun hg j ↦ (hg j).of_areHomotopic (h.symm.comp_left _)⟩

private theorem preimage_fullVertexImage_eq_componentSubcomplex {A B D S : SSet.{u}}
    (f : A ⟶ B) (i : D ⟶ B) (g : A ⟶ S) (P : π₀ S → Prop)
    (h : ∀ x : A _⦋0⦌, f.app _ x ∈ Set.range (i.app (op ⦋0⦌)) ↔ P (π₀.mk (g.app _ x))) :
    (fullVertexImage i).preimage f = (componentSubcomplex P).preimage g := by
  ext n s
  change (∀ v : ⦋0⦌ ⟶ n.unop, B.map v.op (f.app n s) ∈ Set.range (i.app (op ⦋0⦌))) ↔
    ∀ v : ⦋0⦌ ⟶ n.unop, P (π₀.mk (S.map v.op (g.app n s)))
  simp only [← NatTrans.naturality_apply, h]

private theorem stagewiseExact_transport {J : SSet.{u+1}} (c : simplicialRightCone J ⟶ catInfinity.{u})
    {E' E : SmallQuasicategory.{u}} (hx : E' = E) (f : (coconeApex c).val ⟶ E'.val) :
    stagewiseExact c E' f ↔ stagewiseExact c E (f ≫ eqToHom (congrArg (fun A : SmallQuasicategory.{u} ↦ A.val) hx)) := by
  subst E
  simp only [eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 650000 in
/-- The ambient cone restriction pulls back the actual left-exact cone
fiber to the subspace selected stagewise on maps of the actual apex. -/
theorem preimage_ambientLexFiber_stagewise {J : SSet.{u+1}} (p : J ⟶ catLex)
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (hc : simplicialRightConeDiagram.app J ≫ c = p ≫ catInfinityLex.{u}.ι)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) (E : SmallQuasicategory.{u})
    (hy : y ≫ catInfinityLex.{u}.ι = SSet.const (catInfinity.vertexEquiv.symm E)) :
    (fullVertexImage (ambientLexFiberInclusion p y hy)).preimage
      (restrictFiber c (simplicialRightConeDiagram.app J) hc (SSet.const (catInfinity.vertexEquiv.symm E))) =
    (catCylinderSelection (coconeApex c) E (stagewiseExact c E)
      (stagewiseExact_homotopyInvariant c)).preimage (coneApexCylinderMap c E) := by
  let w := (SSet.const (catInfinity.vertexEquiv.symm E) : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u})
  let r := restrictFiber c (simplicialRightConeDiagram.app J) hc w
  apply preimage_fullVertexImage_eq_componentSubcomplex
  intro x
  let v := SSet.yonedaEquiv.symm x
  let b := fiberCone c w v
  let hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c :=
    (simplicialUndercategoryFiberHomEquiv c w Δ[0] v).property.1
  have hE : coconeApex b = E := by
    have he := (simplicialUndercategoryFiberHomEquiv c w Δ[0] v).property.2
    have he' := he.trans (SSet.comp_const _ _)
    exact (congrArg (fun a : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u} ↦
      catInfinity.vertexEquiv (SSet.yonedaEquiv a)) he').trans (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  have hr : SSet.yonedaEquiv (v ≫ r) = r.app _ x := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (r.app _) (show SSet.yonedaEquiv v = x from Equiv.apply_symm_apply _ _)
  have hv :
      SSet.yonedaEquiv (v ≫ coneApexCylinderMap c E) = (coneApexCylinderMap c E).app _ x := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg ((coneApexCylinderMap c E).app _) (show SSet.yonedaEquiv v = x from Equiv.apply_symm_apply _ _)
  change r.app _ x ∈ Set.range ((ambientLexFiberInclusion p y hy).app (op ⦋0⦌)) ↔ _
  rw [← hr, mem_range_ambientLexFiberInclusion_iff, fiberCone_restrict, ← hv]
  have hk := catCylinderPredicate_on_apex c E v (stagewiseExact c E) (stagewiseExact_homotopyInvariant c)
  exact ((exactExtension_iff_stagewise c b hb).trans (stagewiseExact_transport c hE _)).trans hk.symm



private theorem leftExact_transport {D E' E : SmallQuasicategory.{u}}
    (hx : E' = E) (f : D.val ⟶ E'.val) :
    PreservesFiniteLimitDiagrams f ↔
      PreservesFiniteLimitDiagrams (f ≫ eqToHom (congrArg (fun A : SmallQuasicategory.{u} ↦ A.val) hx)) := by
  subst E
  simp only [eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 650000 in
private theorem exactExtendedCone_iff_apex {J : SSet.{u+1}}
    (q : simplicialRightCone J ⟶ catLex)
    (b : simplicialRightCone (simplicialRightCone J) ⟶ catInfinity.{u})
    (hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = q ≫ catInfinityLex.{u}.ι) :
    (∀ j : (Δ[0] : SSet.{u+1}) ⟶ simplicialRightCone J,
      PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (coconeLeg b j))) ↔
      PreservesFiniteLimitDiagrams (extendedApexFunctor (q ≫ catInfinityLex.{u}.ι) b hb) := by
  let c := q ≫ catInfinityLex.{u}.ι
  have ha : PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor
      (coconeLeg b (simplicialRightConePoint.app J))) ↔
      PreservesFiniteLimitDiagrams (extendedApexFunctor c b hb) := by
    rw [coconeLeg_apex_eq_edgeEquiv c b hb,
      CatEdge.edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)]
  refine ⟨fun h ↦ ha.1 (h (simplicialRightConePoint.app J)), fun h v ↦ ?_⟩
  rcases simplicialJoin_vertex_cases v with ⟨j, hj⟩ | ⟨z, hz⟩
  · change v = j ≫ simplicialRightConeDiagram.app J at hj
    rw [hj, coconeLeg_restrictBase]
    apply (exactExtension_iff_stagewise c b hb).2 _ j
    intro k
    apply PreservesFiniteLimitDiagrams.comp _ h
    have hk := ((factorsThrough_catInfinityLex_iff c).1 ⟨q, rfl⟩).2
      (coconeLeg (𝟙 (simplicialRightCone J)) (SSet.yonedaEquiv.symm k))
    have he : coconeLeg (𝟙 (simplicialRightCone J)) (SSet.yonedaEquiv.symm k) ≫ c =
        coconeLeg c (SSet.yonedaEquiv.symm k) := by
      simp only [coconeLeg, Category.assoc]
      exact congrArg ((prefixPointJoinStdIso 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm k ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ ·) (Category.id_comp c)
    rw [he, coconeLeg_eq_edgeEquiv,
      CatEdge.edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)] at hk
    exact hk
  · change v = z ≫ simplicialRightConePoint.app J at hz
    rw [hz, stdSimplex.isTerminalObj₀.hom_ext z (𝟙 _), Category.id_comp]
    exact ha.2 h

set_option maxHeartbeats 750000 in
/-- For the completed cone, lifting a strict-fiber vertex is precisely
left exactness of the original map from its apex. -/
theorem preimage_ambientLexFiber_apex {J : SSet.{u+1}} (q : simplicialRightCone J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) (E : SmallQuasicategory.{u})
    (hy : y ≫ catInfinityLex.{u}.ι = SSet.const (catInfinity.vertexEquiv.symm E)) :
    fullVertexImage (ambientLexFiberInclusion q y hy) =
      (catCylinderSelection (coconeApex (q ≫ catInfinityLex.{u}.ι)) E PreservesFiniteLimitDiagrams
        leftExact_homotopyInvariant).preimage (coneApexCylinderMap (q ≫ catInfinityLex.{u}.ι) E) := by
  let w := (SSet.const (catInfinity.vertexEquiv.symm E) : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u})
  let c := q ≫ catInfinityLex.{u}.ι
  rw [← Subcomplex.preimage_id (fullVertexImage (ambientLexFiberInclusion q y hy))]
  apply preimage_fullVertexImage_eq_componentSubcomplex
  intro x
  let v := SSet.yonedaEquiv.symm x
  let b := fiberCone c w v
  let hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c :=
    (simplicialUndercategoryFiberHomEquiv c w Δ[0] v).property.1
  have hE : coconeApex b = E := by
    have he := (simplicialUndercategoryFiberHomEquiv c w Δ[0] v).property.2
    have he' := he.trans (SSet.comp_const _ _)
    exact (congrArg (fun a : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u} ↦
      catInfinity.vertexEquiv (SSet.yonedaEquiv a)) he').trans (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  have hv : SSet.yonedaEquiv (v ≫ coneApexCylinderMap c E) = (coneApexCylinderMap c E).app _ x := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg ((coneApexCylinderMap c E).app _) (show SSet.yonedaEquiv v = x from Equiv.apply_symm_apply _ _)
  change x ∈ Set.range ((ambientLexFiberInclusion q y hy).app (op ⦋0⦌)) ↔ _
  rw [← hv]
  conv_lhs => rw [← show SSet.yonedaEquiv v = x from Equiv.apply_symm_apply _ _]
  rw [mem_range_ambientLexFiberInclusion_iff]
  have hk := catCylinderPredicate_on_apex c E v (fun f ↦ PreservesFiniteLimitDiagrams f)
    leftExact_homotopyInvariant
  exact ((exactExtendedCone_iff_apex q b hb).trans (leftExact_transport hE _)).trans hk.symm

end

end HigherToposTheory.FiniteLimitColimit
