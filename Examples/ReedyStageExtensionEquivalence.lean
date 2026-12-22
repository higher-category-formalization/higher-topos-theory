module

import HigherToposTheory.Chapter1.ReedySimplexCategory
import HigherToposTheory.Chapter1.ReedyStageExtensionEquivalence
import Mathlib.CategoryTheory.SingleObj
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Moving examples and refutation of the uncorrected HTT Corollary A.2.9.15

1. On `SimplexCategory` equipped with its canonical `GoodFiltration` by simplex degree,
   we exercise:
   - the naturality bijection `stageNatTransEquiv` for a non-identity earlier involution
     on a moving cosimplicial cylinder distinguishing `δ 1 ≠ δ 0` and `σ 0 ≫ δ 1 ≠ 𝟙`;
   - the categorical equivalence `stageExtensionCatEquivalence` on a non-constant 3-point
     extension constructed via `enlargedStageFunctorEquivLatchingMatching.symm`, with two
     distinct endomorphisms fixing both boundary endpoints `0, 2` and differing on the
     interior vertex `1`;
   - the stage lifting equivalence `stageLiftEquiv` on the boundary inclusion
     `stdEdge ⟶ threePointDiagram` producing two distinct diagonal lifts against the
     terminal map; and
   - the direct `GoodFiltration.stageExtensionCatEquivalence` on `simplexFiltration`.
2. On the one-object additive monoid `SingleObj (Multiplicative ℕ)` (Hub #2852), we
   refute the uncorrected printed statement of HTT Corollary A.2.9.15 directly using
   `GoodFiltration.bijective_enlargedStageExtraction_iff_endo_eq_id`.
-/

open CategoryTheory Limits SimplexCategory
open HigherToposTheory HigherToposTheory.ReedyCategory
open scoped Simplicial

namespace HigherToposTheory.ReedyStageExtensionEquivalenceExamples

/-! ## Part 1: Moving non-constant examples on `SimplexCategory` -/

section SimplexMoving

set_option backward.isDefEq.respectTransparency false

private abbrev R : ReedyCategory SimplexCategory := simplexReedyCategory

private theorem nat_lt_omega0 (n : ℕ) : (n : Ordinal) < Ordinal.omega0 :=
  Ordinal.lt_omega0.2 ⟨n, rfl⟩

private noncomputable def simplexFiltration : GoodFiltration R where
  length := Ordinal.omega0
  stage :=
    { toFun := fun n ↦ ⟨(n.len : Ordinal), nat_lt_omega0 n.len⟩
      invFun := fun β ↦ ⦋(Ordinal.lt_omega0.1 β.property).choose⦌
      left_inv := fun n ↦ by
        apply SimplexCategory.ext
        exact Nat.cast_injective (Ordinal.lt_omega0.1 (nat_lt_omega0 n.len)).choose_spec.symm
      right_inv := fun β ↦ by
        apply Subtype.ext
        exact (Ordinal.lt_omega0.1 β.property).choose_spec.symm }
  strictMono := by
    intro a b h
    have hlt : a.len < b.len := by
      induction h with
      | single step => exact SimplexCategory.reedyStructure.deg_lt_of_reedyStep step
      | tail _ step ih => exact ih.trans (SimplexCategory.reedyStructure.deg_lt_of_reedyStep step)
    exact Nat.cast_lt.mpr hlt

private noncomputable abbrev stageOne : Set.Iio simplexFiltration.length :=
  ⟨(1 : ℕ), nat_lt_omega0 1⟩

private theorem left_endo_stageOne (f : simplexFiltration.adjoined stageOne ⟶
    simplexFiltration.adjoined stageOne) (hf : R.left f) : f = 𝟙 _ := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₁_of_eq hf rfl
  rfl

private theorem right_endo_stageOne (f : simplexFiltration.adjoined stageOne ⟶
    simplexFiltration.adjoined stageOne) (hf : R.right f) : f = 𝟙 _ := by
  obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₂_of_eq hf rfl
  rfl

private abbrev P : ObjectProperty SimplexCategory := fun a ↦ a.len = 0
private abbrev j : SimplexCategory := ⦋1⦌
private abbrev Q : ObjectProperty SimplexCategory := enlargedStageProperty P j

private theorem stageOneExt : R.StageExtension P j where
  earlier := by
    intro a b h hb
    have hab : a.len < b.len := SimplexCategory.reedyStructure.deg_lt_of_reedyStep h
    change b.len = 0 at hb
    omega
  predecessors := by
    intro a h
    have ha : a.len < 1 := SimplexCategory.reedyStructure.deg_lt_of_reedyStep h
    change a.len = 0
    omega
  new_not_earlier := by decide
  left_endomorphism f hf := by
    obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₁_of_eq hf rfl
    rfl
  right_endomorphism f hf := by
    obtain ⟨_⟩ := SimplexCategory.reedyStructure.identities_of_prop₂_of_eq hf rfl
    rfl

private abbrev q0 : Q.FullSubcategory := ⟨⦋0⦌, Or.inl rfl⟩
private abbrev q1 : Q.FullSubcategory := ⟨⦋1⦌, Or.inr rfl⟩
private abbrev d1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
private abbrev d0 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)
private abbrev s0 : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ (0 : Fin 1)

/-- A moving cosimplicial cylinder diagram `Bool × Δ[n]` on `Q`:
`⦋0⦌ ↦ Bool × Fin 1` and `⦋1⦌ ↦ Bool × Fin 2`, with `δ 1(b, 0) = (b, 0)`,
`δ 0(b, 0) = (b, 1)`, and `σ 0(b, i) = (b, 0)`. -/
private def movingCylinder : Q.FullSubcategory ⥤ Type where
  obj a := Bool × Fin (a.obj.len + 1)
  map f := TypeCat.ofHom fun p ↦ (p.1, f.hom.toOrderHom p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The non-identity involution `b ↦ !b` on the earlier stage `⦋0⦌ ↦ Bool × Fin 1`. -/
private def earlierFlip :
    earlierToEnlargedStage P j ⋙ movingCylinder ⟶
      earlierToEnlargedStage P j ⋙ movingCylinder where
  app _ := TypeCat.ofHom fun p ↦ (!p.1, p.2)
  naturality a b f := by
    rcases a with ⟨ao, ha⟩
    rcases b with ⟨bo, hb⟩
    have ha' : ao = ⦋0⦌ := SimplexCategory.ext ha
    have hb' : bo = ⦋0⦌ := SimplexCategory.ext hb
    subst ha'; subst hb'
    apply ConcreteCategory.hom_ext
    intro p
    simp [movingCylinder]

/-- Moving naturality witness for `stageNatTransEquiv`: extending the non-identity earlier
involution `earlierFlip` by `(b, i) ↦ (!b, i)` yields a non-identity natural transformation
on the enlarged stage whose naturality respects both distinct cofaces `δ 1 ≠ δ 0` and the
nonidentity endomorphism `σ 0 ≫ δ 1`. -/
example :
    ∃ α : {α : movingCylinder ⟶ movingCylinder //
        Functor.whiskerLeft (earlierToEnlargedStage P j) α = earlierFlip},
      α.1.app q1 (false, 0) = (true, 0) ∧
      α.1.app q1 (false, 1) = (true, 1) ∧
      movingCylinder.map (ObjectProperty.homMk d1 : q0 ⟶ q1) (false, 0) ≠
        movingCylinder.map (ObjectProperty.homMk d0 : q0 ⟶ q1) (false, 0) ∧
      movingCylinder.map (ObjectProperty.homMk (s0 ≫ d1) : q1 ⟶ q1) (false, 1) ≠ (false, 1) := by
  let flip1 : movingCylinder.obj q1 ⟶ movingCylinder.obj q1 :=
    TypeCat.ofHom fun p ↦ (!p.1, p.2)
  have hL : R.stageIncoming movingCylinder ≫ flip1 =
      R.latchingColimitMap earlierFlip ≫ R.stageIncoming movingCylinder := by
    apply colimit.hom_ext
    intro a
    rw [R.stageIncoming_ι_assoc, R.latchingColimitMap_ι_assoc, R.stageIncoming_ι]
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  have hM : flip1 ≫ R.stageOutgoing movingCylinder =
      R.stageOutgoing movingCylinder ≫ R.matchingLimitMap earlierFlip := by
    apply limit.hom_ext
    intro b
    rw [Category.assoc, R.stageOutgoing_π, Category.assoc, R.matchingLimitMap_π,
      ← Category.assoc, R.stageOutgoing_π]
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  let data : R.StageMorphismData (P := P) (j := j) earlierFlip := ⟨flip1, hL, hM⟩
  let α := (R.stageNatTransEquiv stageOneExt movingCylinder movingCylinder earlierFlip).symm data
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · have h := R.stageNatTransEquiv_symm_app_new stageOneExt movingCylinder movingCylinder
      earlierFlip data
    exact congrArg (fun k : movingCylinder.obj q1 ⟶ movingCylinder.obj q1 ↦ k (false, 0)) h
  · have h := R.stageNatTransEquiv_symm_app_new stageOneExt movingCylinder movingCylinder
      earlierFlip data
    exact congrArg (fun k : movingCylinder.obj q1 ⟶ movingCylinder.obj q1 ↦ k (false, 1)) h
  · intro h
    have h2 : (d1.toOrderHom 0 : Fin 2) = d0.toOrderHom 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · intro h
    have h2 : ((s0 ≫ d1).toOrderHom 1 : Fin 2) = 1 := congrArg Prod.snd h
    exact absurd h2 (by decide)

/-- The standard edge cosimplicial diagram `⦋0⦌ ↦ Fin 1`, `⦋1⦌ ↦ Fin 2`. -/
private def stdEdge : Q.FullSubcategory ⥤ Type where
  obj a := Fin (a.obj.len + 1)
  map f := TypeCat.ofHom f.hom.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev baseOne : P.FullSubcategory ⥤ Type :=
  earlierToEnlargedStage P j ⋙ stdEdge

private theorem subsingleton_baseOne (x : P.FullSubcategory) : Subsingleton (baseOne.obj x) :=
  ⟨fun a b ↦ Fin.ext (by
    have hx : ((earlierToEnlargedStage P j).obj x).obj.len = 0 := x.property
    have ha := a.isLt
    have hb := b.isLt
    omega)⟩

/-- A 3-point latching-matching factorization extending `baseOne`, placing the two cofaces
`δ 1, δ 0` at `0, 2 : Fin 3` while leaving `1 : Fin 3` as a free interior vertex. -/
private noncomputable def threePointFact :
    R.LatchingMatchingFactorization (j := j) baseOne where
  obj := Fin 3
  incoming := colimit.desc (R.latchingDiagram baseOne)
    { pt := Fin 3
      ι :=
        { app := fun a ↦ TypeCat.ofHom fun _ ↦
            if (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0 then (0 : Fin 3) else (2 : Fin 3)
          naturality := fun a b u ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            rcases a with ⟨⟨⟨ao, ha⟩, _, af⟩, hfa⟩
            rcases b with ⟨⟨⟨bo, hb⟩, _, bf⟩, hfb⟩
            have ha' : ao = ⦋0⦌ := SimplexCategory.ext ha
            have hb' : bo = ⦋0⦌ := SimplexCategory.ext hb
            subst ha'; subst hb'
            have hu : u.hom.left.hom = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
            have hhom : af = bf := by
              have hw := u.hom.w
              change u.hom.left.hom ≫ bf = af at hw
              rw [hu, Category.id_comp] at hw
              exact hw.symm
            subst hhom
            rfl } }
  outgoing := limit.lift (R.stageMatchingDiagram baseOne)
    { pt := Fin 3
      π :=
        { app := fun b ↦ TypeCat.ofHom fun _ ↦ (⟨0, Nat.zero_lt_succ _⟩ : Fin (b.obj.right.obj.len + 1))
          naturality := fun b c u ↦ by
            apply ConcreteCategory.hom_ext
            intro _
            exact (subsingleton_baseOne c.obj.right).elim _ _ } }
  fac := by
    apply limit.hom_ext
    intro b
    apply colimit.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro _
    exact (subsingleton_baseOne b.obj.right).elim _ _

/-- The non-constant endomorphism of `threePointFact` that fixes both boundary points `0, 2`
and collapses the free interior point `1 ↦ 0`. -/
private noncomputable def collapseEndo : threePointFact ⟶ threePointFact where
  hom := TypeCat.ofHom (fun k : Fin 3 ↦ if k = 2 then (2 : Fin 3) else (0 : Fin 3))
  comm_incoming := by
    apply colimit.hom_ext
    intro a
    rw [← Category.assoc]
    simp only [threePointFact, colimit.ι_desc]
    apply ConcreteCategory.hom_ext
    intro _
    change (if (if (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0 then (0 : Fin 3) else 2) = 2
      then (2 : Fin 3) else 0) =
      if (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0 then (0 : Fin 3) else 2
    by_cases h0 : (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0
    · simp only [ite_eq_left h0]; rfl
    · simp only [ite_eq_right h0]; rfl
  comm_outgoing := by
    apply limit.hom_ext
    intro b
    change _ ≫ threePointFact.outgoing ≫ limit.π (R.stageMatchingDiagram baseOne) b =
      threePointFact.outgoing ≫ limit.π (R.stageMatchingDiagram baseOne) b
    simp only [threePointFact, limit.lift_π]
    rfl

private theorem id_ne_collapseEndo : (𝟙 threePointFact : threePointFact ⟶ threePointFact) ≠
    collapseEndo := by
  intro h
  have h1 : ((𝟙 threePointFact : threePointFact ⟶ threePointFact).hom : Fin 3 ⟶ Fin 3) (1 : Fin 3) =
      (collapseEndo.hom : Fin 3 ⟶ Fin 3) (1 : Fin 3) :=
    congrArg (fun m : threePointFact ⟶ threePointFact ↦ (m.hom : Fin 3 ⟶ Fin 3) (1 : Fin 3)) h
  change (1 : Fin 3) = (0 : Fin 3) at h1
  exact absurd h1 (by decide)

/-- Moving categorical equivalence witness via `stageExtensionCatEquivalence`:
applying the inverse equivalence to `threePointFact` yields a strict stage extension
`E : StrictStageExtension P j baseOne` whose two distinct endomorphisms `𝟙` and `collapseEndo`
correspond to two distinct endomorphisms of `E` restricting to the identity on `⦋0⦌`,
while `E.functor` genuinely separates the two cofaces `δ 1 ≠ δ 0`. -/
example :
    let equiv := R.stageExtensionCatEquivalence stageOneExt baseOne
    let E : StrictStageExtension P j baseOne := equiv.inverse.obj threePointFact
    ∃ (e₁ e₂ : E ⟶ E), e₁ ≠ e₂ ∧ equiv.functor.map e₁ ≠ equiv.functor.map e₂ ∧
      ∀ x : E.functor.obj q0,
        E.functor.map (ObjectProperty.homMk d1 : q0 ⟶ q1) x ≠
          E.functor.map (ObjectProperty.homMk d0 : q0 ⟶ q1) x := by
  intro equiv E
  let e₁ : E ⟶ E := equiv.inverse.map (𝟙 threePointFact)
  let e₂ : E ⟶ E := equiv.inverse.map collapseEndo
  have hene : e₁ ≠ e₂ := fun h ↦ id_ne_collapseEndo (equiv.inverse.map_injective h)
  have hfne : equiv.functor.map e₁ ≠ equiv.functor.map e₂ :=
    fun h ↦ hene (equiv.functor.map_injective h)
  refine ⟨e₁, e₂, hene, hfne, ?_⟩
  intro x hd
  let iso : equiv.functor.obj E ≅ threePointFact := equiv.counitIso.app threePointFact
  have hd1R : R.right d1 := by
    rw [simplexReedyCategory_right_iff]
    exact fun a b _ ↦ Fin.ext (by
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      have := a.isLt; have := b.isLt; omega)
  have hd0R : R.right d0 := by
    rw [simplexReedyCategory_right_iff]
    exact fun a b _ ↦ Fin.ext (by
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      have := a.isLt; have := b.isLt; omega)
  let a1 : R.LatchingIndex (P := P) (j := j) :=
    ⟨CostructuredArrow.mk (Y := (⟨⦋0⦌, rfl⟩ : P.FullSubcategory)) d1, hd1R⟩
  let a0 : R.LatchingIndex (P := P) (j := j) :=
    ⟨CostructuredArrow.mk (Y := (⟨⦋0⦌, rfl⟩ : P.FullSubcategory)) d0, hd0R⟩
  have hcomm := iso.hom.comm_incoming
  have ha1 : (colimit.ι (R.latchingDiagram baseOne) a1 ≫ (equiv.functor.obj E).incoming ≫ iso.hom.hom) (0 : Fin 1) =
      (colimit.ι (R.latchingDiagram baseOne) a1 ≫ threePointFact.incoming) (0 : Fin 1) := by
    rw [hcomm]
  have ha0 : (colimit.ι (R.latchingDiagram baseOne) a0 ≫ (equiv.functor.obj E).incoming ≫ iso.hom.hom) (0 : Fin 1) =
      (colimit.ι (R.latchingDiagram baseOne) a0 ≫ threePointFact.incoming) (0 : Fin 1) := by
    rw [hcomm]
  have : HasColimit (R.latchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.functor)) :=
    E.restrict_eq.symm ▸ inferInstance
  have : HasLimit (R.stageMatchingDiagram (j := j) (earlierToEnlargedStage P j ⋙ E.functor)) :=
    E.restrict_eq.symm ▸ inferInstance
  have hstage := R.stageIncoming_eqToHom (P := P) (j := j) E.restrict_eq
  have heqF : equiv.functor.obj E = R.enlargedStageExtraction baseOne ⟨E.functor, E.restrict_eq⟩ := by
    simp only [equiv, R.stageExtensionCatEquivalence_functor,
      R.strictStageExtensionToFactorization_obj]
  have heval : ∀ (a : R.LatchingIndex (P := P) (j := j)),
      colimit.ι (R.latchingDiagram baseOne) a ≫
        (R.enlargedStageExtraction baseOne ⟨E.functor, E.restrict_eq⟩).incoming =
      (eqToHom (congrArg (fun F : P.FullSubcategory ⥤ Type ↦ F.obj a.obj.left) E.restrict_eq.symm)) ≫
        E.functor.map (ObjectProperty.homMk a.obj.hom :
          ⟨a.obj.left.obj, Or.inl a.obj.left.property⟩ ⟶ q1) ≫
        eqToHom (R.enlargedStageExtraction_obj baseOne ⟨E.functor, E.restrict_eq⟩).symm := by
    intro a
    have h1 := congrArg (colimit.ι (R.latchingDiagram baseOne) a ≫ · ≫
      eqToHom (R.enlargedStageExtraction_obj baseOne ⟨E.functor, E.restrict_eq⟩).symm) hstage
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1
    rw [R.latchingColimitMap_ι_assoc, R.stageIncoming_ι_assoc] at h1
    rw [← h1]
    have happ : ∀ {F₁ F₂ : P.FullSubcategory ⥤ Type} (he : F₁ = F₂) (z : P.FullSubcategory),
        (eqToHom he : F₁ ⟶ F₂).app z = eqToHom (congrArg (fun F ↦ F.obj z) he) := by
      rintro _ _ rfl _; rfl
    rw [happ]
  have hsubQ0 : Subsingleton (E.functor.obj q0) := by
    have hq : E.functor.obj q0 = Fin 1 :=
      congrArg (fun F : P.FullSubcategory ⥤ Type ↦ F.obj ⟨⦋0⦌, rfl⟩) E.restrict_eq
    rw [hq]; infer_instance
  have hL1 : (colimit.ι (R.latchingDiagram baseOne) a1 ≫ (equiv.functor.obj E).incoming) (0 : Fin 1) =
      (colimit.ι (R.latchingDiagram baseOne) a0 ≫ (equiv.functor.obj E).incoming) (0 : Fin 1) := by
    have hL1' : (colimit.ι (R.latchingDiagram baseOne) a1 ≫
        (R.enlargedStageExtraction baseOne ⟨E.functor, E.restrict_eq⟩).incoming) (0 : Fin 1) =
        (colimit.ι (R.latchingDiagram baseOne) a0 ≫
          (R.enlargedStageExtraction baseOne ⟨E.functor, E.restrict_eq⟩).incoming) (0 : Fin 1) := by
      rw [heval a1, heval a0]
      simp only [types_comp_apply]
      have h0 : (eqToHom (congrArg (fun F : P.FullSubcategory ⥤ Type ↦ F.obj a1.obj.left) E.restrict_eq.symm)) (0 : Fin 1) = x :=
        hsubQ0.elim _ _
      have h0' : (eqToHom (congrArg (fun F : P.FullSubcategory ⥤ Type ↦ F.obj a0.obj.left) E.restrict_eq.symm)) (0 : Fin 1) = x :=
        hsubQ0.elim _ _
      exact congrArg (eqToHom (R.enlargedStageExtraction_obj baseOne ⟨E.functor, E.restrict_eq⟩).symm)
        ((congrArg (E.functor.map (ObjectProperty.homMk d1 : q0 ⟶ q1)) h0).trans
          (hd.trans (congrArg (E.functor.map (ObjectProperty.homMk d0 : q0 ⟶ q1)) h0').symm))
    have htransport : ∀ {T₁ T₂ : R.LatchingMatchingFactorization (j := j) baseOne} (he : T₁ = T₂),
        (colimit.ι (R.latchingDiagram baseOne) a1 ≫ T₂.incoming) (0 : Fin 1) =
          (colimit.ι (R.latchingDiagram baseOne) a0 ≫ T₂.incoming) (0 : Fin 1) →
        (colimit.ι (R.latchingDiagram baseOne) a1 ≫ T₁.incoming) (0 : Fin 1) =
          (colimit.ι (R.latchingDiagram baseOne) a0 ≫ T₁.incoming) (0 : Fin 1) := by
      rintro _ _ rfl h; exact h
    exact htransport heqF hL1'
  have h3 : (colimit.ι (R.latchingDiagram baseOne) a1 ≫ threePointFact.incoming) (0 : Fin 1) =
      (colimit.ι (R.latchingDiagram baseOne) a0 ≫ threePointFact.incoming) (0 : Fin 1) := by
    rw [← ha1, ← ha0]
    exact congrArg iso.hom.hom hL1
  simp only [threePointFact, colimit.ι_desc] at h3
  change (0 : Fin 3) = (2 : Fin 3) at h3
  exact absurd h3 (by decide)

/-- Moving witness for `stageLiftEquiv`: the boundary inclusion `stdEdge ⟶ threePointDiagram`
admits two distinct diagonal lifts against the terminal map `threePointDiagram ⟶ constUnit`
(corresponding to the identity and interior-point collapse on `Fin 3`). -/
example :
    let E := (R.enlargedStageFunctorEquivLatchingMatching stageOneExt baseOne).symm threePointFact
    let threePointDiagram : Q.FullSubcategory ⥤ Type := E.1
    let constUnit : Q.FullSubcategory ⥤ Type := (Functor.const _).obj PUnit
    let p : threePointDiagram ⟶ constUnit :=
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit }
    ∃ (i : stdEdge ⟶ threePointDiagram)
      (h₁ h₂ : {h : threePointDiagram ⟶ threePointDiagram //
        Functor.whiskerLeft (earlierToEnlargedStage P j) h = 𝟙 _ ∧
        i ≫ h = i ∧ h ≫ p = p}),
      h₁ ≠ h₂ := by
  intro E threePointDiagram constUnit p
  let iEar : earlierToEnlargedStage P j ⋙ stdEdge ⟶
      earlierToEnlargedStage P j ⋙ threePointDiagram := eqToHom E.2.symm
  let iEarInv : earlierToEnlargedStage P j ⋙ threePointDiagram ⟶
      earlierToEnlargedStage P j ⋙ stdEdge := eqToHom E.2
  have hfac : R.enlargedStageExtraction baseOne E = threePointFact := by
    rw [R.enlargedStageExtraction_eq_equiv]
    exact (R.enlargedStageFunctorEquivLatchingMatching stageOneExt baseOne).apply_symm_apply
      threePointFact
  have hobj : threePointDiagram.obj q1 = Fin 3 :=
    (R.enlargedStageExtraction_obj baseOne E).symm.trans
      (congrArg LatchingMatchingFactorization.obj hfac)
  have hin_stage : R.latchingColimitMap iEar ≫ R.stageIncoming threePointDiagram ≫
      eqToHom hobj = threePointFact.incoming := by
    have h1 := R.stageIncoming_eqToHom (P := P) (j := j) E.2
    have h2 : ∀ {T₁ T₂ : R.LatchingMatchingFactorization (j := j) baseOne} (he : T₁ = T₂),
        T₁.incoming ≫ eqToHom (congrArg LatchingMatchingFactorization.obj he) = T₂.incoming := by
      rintro _ _ rfl
      simp
    have h2' := h2 hfac
    have h1' := congrArg (· ≫ eqToHom hobj) h1
    calc R.latchingColimitMap iEar ≫ R.stageIncoming threePointDiagram ≫ eqToHom hobj
        = (R.latchingColimitMap iEar ≫ R.stageIncoming threePointDiagram) ≫ eqToHom hobj :=
            (Category.assoc _ _ _).symm
      _ = ((R.enlargedStageExtraction baseOne E).incoming ≫
            eqToHom (R.enlargedStageExtraction_obj baseOne E)) ≫ eqToHom hobj := h1'
      _ = (R.enlargedStageExtraction baseOne E).incoming ≫
            eqToHom (congrArg LatchingMatchingFactorization.obj hfac) := by
            simp only [Category.assoc, eqToHom_trans]
      _ = threePointFact.incoming := h2'
  let incl : Fin 2 ⟶ Fin 3 := TypeCat.ofHom fun k : Fin 2 ↦ if k = 0 then (0 : Fin 3) else 2
  let iNew : stdEdge.obj q1 ⟶ threePointDiagram.obj q1 := incl ≫ eqToHom hobj.symm
  have hiL : R.stageIncoming stdEdge ≫ iNew =
      R.latchingColimitMap iEar ≫ R.stageIncoming threePointDiagram := by
    have hin_eq : R.latchingColimitMap iEar ≫ R.stageIncoming threePointDiagram =
        threePointFact.incoming ≫ eqToHom hobj.symm := by
      rw [← hin_stage, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hin_eq]
    simp only [iNew, ← Category.assoc]
    congr 1
    apply colimit.hom_ext
    intro a
    rw [R.stageIncoming_ι_assoc]
    simp only [threePointFact, colimit.ι_desc]
    apply ConcreteCategory.hom_ext
    intro x
    have hx : x = (⟨0, Nat.zero_lt_succ _⟩ : Fin (a.obj.left.obj.len + 1)) :=
      (subsingleton_baseOne a.obj.left).elim _ _
    rw [hx]
    change (if a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩ = 0 then (0 : Fin 3) else 2) =
      if (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0 then 0 else 2
    by_cases h0 : (a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩).val = 0
    · have h0' : a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩ = 0 := Fin.ext h0
      simp only [ite_eq_left h0, ite_eq_left h0']
    · have h0' : a.obj.hom.toOrderHom ⟨0, Nat.zero_lt_succ _⟩ ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      simp only [ite_eq_right h0, ite_eq_right h0']
  have hsubMatch : ∀ b : R.StageMatchingIndex (P := P) (j := j),
      Subsingleton ((R.stageMatchingDiagram (earlierToEnlargedStage P j ⋙ threePointDiagram)).obj b) := by
    intro b
    have hq : (R.stageMatchingDiagram (earlierToEnlargedStage P j ⋙ threePointDiagram)).obj b =
        baseOne.obj b.obj.right :=
      congrArg (fun F : P.FullSubcategory ⥤ Type ↦ F.obj b.obj.right) E.2
    exact hq ▸ subsingleton_baseOne b.obj.right
  have hiM : iNew ≫ R.stageOutgoing threePointDiagram =
      R.stageOutgoing stdEdge ≫ R.matchingLimitMap iEar := by
    apply limit.hom_ext
    intro b
    apply ConcreteCategory.hom_ext
    intro _
    exact (hsubMatch b).elim _ _
  let i : stdEdge ⟶ threePointDiagram :=
    ((R.stageNatTransEquiv stageOneExt stdEdge threePointDiagram iEar).symm ⟨iNew, hiL, hiM⟩).1
  have hi_app : i.app q1 = iNew :=
    R.stageNatTransEquiv_symm_app_new stageOneExt stdEdge threePointDiagram iEar ⟨iNew, hiL, hiM⟩
  have hsq : i ≫ p = i ≫ p := rfl
  let lEar : earlierToEnlargedStage P j ⋙ threePointDiagram ⟶
      earlierToEnlargedStage P j ⋙ threePointDiagram := 𝟙 _
  have hl_top : Functor.whiskerLeft (earlierToEnlargedStage P j) i ≫ lEar =
      Functor.whiskerLeft (earlierToEnlargedStage P j) i := Category.comp_id _
  have hl_bot : lEar ≫ Functor.whiskerLeft (earlierToEnlargedStage P j) p =
      Functor.whiskerLeft (earlierToEnlargedStage P j) p := Category.id_comp _
  let liftEquiv := R.stageLiftEquiv stageOneExt i p i p hsq lEar hl_top hl_bot
  let dId : threePointDiagram.obj q1 ⟶ threePointDiagram.obj q1 := 𝟙 _
  let dCol : threePointDiagram.obj q1 ⟶ threePointDiagram.obj q1 :=
    eqToHom hobj ≫ collapseEndo.hom ≫ eqToHom hobj.symm
  have hdId_top : R.stageRelativeLatchingMap i ≫ dId = R.stageLiftTop i i lEar hl_top := by
    rw [Category.comp_id]
    apply pushout.hom_ext
    · rw [R.stageRelativeLatchingMap_inl, R.stageLiftTop_inl]
    · rw [R.stageRelativeLatchingMap_inr, R.stageLiftTop_inr]
      simp [lEar, R.latchingColimitMap_id]
  have hdId_bot : dId ≫ R.stageRelativeMatchingMap p = R.stageLiftBottom p p lEar hl_bot := by
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [R.stageRelativeMatchingMap_fst, R.stageLiftBottom_fst]
    · rw [R.stageRelativeMatchingMap_snd, R.stageLiftBottom_snd]
      simp [lEar, R.matchingLimitMap_id]
  have hdCol_top : R.stageRelativeLatchingMap i ≫ dCol = R.stageLiftTop i i lEar hl_top := by
    apply pushout.hom_ext
    · rw [R.stageRelativeLatchingMap_inl_assoc, R.stageLiftTop_inl, hi_app]
      simp only [iNew, dCol, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc incl]
      congr 1
      apply ConcreteCategory.hom_ext
      intro k; fin_cases k <;> rfl
    · rw [R.stageRelativeLatchingMap_inr_assoc, R.stageLiftTop_inr]
      simp only [lEar, R.latchingColimitMap_id, Category.id_comp]
      have hinv : R.latchingColimitMap (j := j) iEarInv ≫ R.latchingColimitMap (j := j) iEar = 𝟙 _ := by
        rw [← R.latchingColimitMap_comp]
        have heq : iEarInv ≫ iEar = 𝟙 _ := by simp [iEar, iEarInv]
        rw [heq, R.latchingColimitMap_id]
      have hinc : R.stageIncoming threePointDiagram ≫ eqToHom hobj =
          R.latchingColimitMap (j := j) iEarInv ≫ threePointFact.incoming := by
        rw [← hin_stage, ← Category.assoc, hinv, Category.id_comp]
      calc R.stageIncoming threePointDiagram ≫ dCol
          = (R.stageIncoming threePointDiagram ≫ eqToHom hobj) ≫
              collapseEndo.hom ≫ eqToHom hobj.symm := by simp [dCol, Category.assoc]
        _ = R.latchingColimitMap (j := j) iEarInv ≫ (threePointFact.incoming ≫ collapseEndo.hom) ≫
              eqToHom hobj.symm := by rw [hinc, Category.assoc, Category.assoc]
        _ = (R.latchingColimitMap (j := j) iEarInv ≫ threePointFact.incoming) ≫ eqToHom hobj.symm := by
              rw [collapseEndo.comm_incoming, Category.assoc]
        _ = R.stageIncoming threePointDiagram := by
              rw [← hinc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hdCol_bot : dCol ≫ R.stageRelativeMatchingMap p = R.stageLiftBottom p p lEar hl_bot := by
    apply pullback.hom_ext
    · rw [Category.assoc, R.stageRelativeMatchingMap_fst, R.stageLiftBottom_fst]
      apply ConcreteCategory.hom_ext; intro _; rfl
    · rw [Category.assoc, R.stageRelativeMatchingMap_snd, R.stageLiftBottom_snd]
      apply limit.hom_ext; intro b
      apply ConcreteCategory.hom_ext; intro _
      exact (hsubMatch b).elim _ _
  let lift₁ : (R.stageLiftSquare i p i p hsq lEar hl_top hl_bot).LiftStruct :=
    ⟨dId, hdId_top, hdId_bot⟩
  let lift₂ : (R.stageLiftSquare i p i p hsq lEar hl_top hl_bot).LiftStruct :=
    ⟨dCol, hdCol_top, hdCol_bot⟩
  have hne : lift₁ ≠ lift₂ := by
    intro h
    have hval := congrArg (fun k ↦ eqToHom hobj.symm ≫ k.l ≫ eqToHom hobj) h
    simp only [lift₁, lift₂, dId, dCol, Category.id_comp, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hval
    have h1 : (𝟙 (Fin 3) : Fin 3 ⟶ Fin 3) (1 : Fin 3) =
        (collapseEndo.hom : Fin 3 ⟶ Fin 3) (1 : Fin 3) :=
      congrArg (fun k : Fin 3 ⟶ Fin 3 ↦ k (1 : Fin 3)) hval
    change (1 : Fin 3) = (0 : Fin 3) at h1
    exact absurd h1 (by decide)
  exact ⟨i, liftEquiv.symm lift₁, liftEquiv.symm lift₂,
    fun h ↦ hne (liftEquiv.symm.injective h)⟩

/-- Moving witness on the actual `GoodFiltration` of `SimplexCategory`: at stage `β = 1`,
`simplexFiltration.stageExtensionCatEquivalence` applies directly with zero extra
assumptions beyond the already-verified endomorphism identities on `⦋1⦌`. -/
example (X : (simplexFiltration.earlier stageOne).FullSubcategory ⥤ Type) :
    Nonempty (simplexFiltration.StageExtensionObj stageOne X ≌
      simplexFiltration.NotationFactorization stageOne X) :=
  ⟨simplexFiltration.stageExtensionCatEquivalence stageOne left_endo_stageOne right_endo_stageOne X⟩

end SimplexMoving

/-! ## Part 2: Refutation of the uncorrected printed HTT Corollary A.2.9.15 (Hub #2852) -/

section Counterexample

private abbrev NatEnd := SingleObj (Multiplicative ℕ)

private def natEndReedy : ReedyCategory NatEnd where
  left := ⊤
  right := MorphismProperty.isomorphisms NatEnd
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq := IsIso.hom_inv_id f
    change Multiplicative.toAdd (inv f : Multiplicative ℕ) + Multiplicative.toAdd f = 0 at eq
    cases a; cases b
    exact ⟨rfl, (Nat.add_eq_zero_iff.mp eq).2⟩
  wellFounded_step := ⟨fun X ↦ ⟨X, fun Y h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim Y X)).elim⟩⟩

private def natEndFiltration : GoodFiltration natEndReedy where
  length := 1
  stage := Equiv.ofUnique _ _
  strictMono := by
    intro X Y h
    induction h with
    | single step => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim
    | tail _ step _ => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim

private abbrev stageZero : Set.Iio natEndFiltration.length :=
  ⟨0, show (0 : Ordinal) < 1 from zero_lt_one⟩

/-- The uncorrected printed statement of HTT Corollary A.2.9.15 is false under
HTT Definition A.2.9.1: on the one-object additive monoid `SingleObj (Multiplicative ℕ)`,
the stage extraction map at stage `0` of its unique good filtration fails to be bijective
on `Type` (in fact fails to be injective on the empty diagram). -/
theorem not_uncorrected_corollary_A_2_9_15 :
    ¬ (∀ {J : Type} [Category.{0} J] (R : ReedyCategory J) (F : GoodFiltration R)
      (β : Set.Iio F.length) (X : (F.earlier β).FullSubcategory ⥤ Type),
      Function.Bijective (R.enlargedStageExtraction (j := F.adjoined β) X)) := by
  intro h
  have hEnd := (natEndFiltration.bijective_enlargedStageExtraction_iff_endo_eq_id stageZero).1
    (h natEndReedy natEndFiltration stageZero)
  let m : natEndFiltration.adjoined stageZero ⟶ natEndFiltration.adjoined stageZero :=
    Multiplicative.ofAdd 1
  have h1 : m = 𝟙 (natEndFiltration.adjoined stageZero) := hEnd.1 m trivial
  exact Nat.one_ne_zero (congrArg Multiplicative.toAdd h1)

end Counterexample

end HigherToposTheory.ReedyStageExtensionEquivalenceExamples
