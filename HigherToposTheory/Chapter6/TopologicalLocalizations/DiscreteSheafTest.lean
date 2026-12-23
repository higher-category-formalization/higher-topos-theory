module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Discrete sheaf test and HTT Lemma 6.2.2.16

Formalization of [HTT Lemma 6.2.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=601)
(April 9, 2017, printed pp. 583–584), for the canonical monomorphism of a sieve, and the
injectivity half of HTT Proposition 6.2.2.17:

- `mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff`: for a small ∞-category `C` and a
  Grothendieck topology `J` on `C`, a sieve `R : ObjectSieve c` belongs to `J.sieves c` if and only
  if its canonical monomorphism `monoOfSieve R : U_R ↪ j(c)` is a `coveringMonos J`-local
  equivalence. The source states this for an arbitrary monomorphism corresponding to `R` and with
  "`L i` is an equivalence" as the conclusion; the bridges are
  `IsStronglySaturated.mem_iff_of_homotopySieve_eq` and the description of the arrows inverted by
  sheafification in `PresheafLocalization`.
- `eq_of_isSiteSheaf_iff`: two topologies with the same sheaves are equal.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Opposite homotopy category isomorphism -/

private theorem opObjEquiv_δ_zero {A : SSet.{v}} (s : A.op _⦋1⦌) :
    SSet.opObjEquiv (A.op.δ 0 s) = A.δ 1 (SSet.opObjEquiv s) := by
  have h : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 2) := by
    ext k; fin_cases k; rfl
  exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map φ.op (SSet.opObjEquiv s)) h

private theorem opObjEquiv_δ_one {A : SSet.{v}} (s : A.op _⦋1⦌) :
    SSet.opObjEquiv (A.op.δ 1 s) = A.δ 0 (SSet.opObjEquiv s) := by
  have h : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
    ext k; fin_cases k; rfl
  exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map φ.op (SSet.opObjEquiv s)) h

private theorem opObjEquiv_symm_δ_zero {A : SSet.{v}} (s : A _⦋1⦌) :
    A.op.δ 0 (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (A.δ 1 s) := by
  apply SSet.opObjEquiv.injective
  rw [opObjEquiv_δ_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem opObjEquiv_symm_δ_one {A : SSet.{v}} (s : A _⦋1⦌) :
    A.op.δ 1 (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (A.δ 0 s) := by
  apply SSet.opObjEquiv.injective
  rw [opObjEquiv_δ_one, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem opObjEquiv_σ_zero {A : SSet.{v}} (x : A.op _⦋0⦌) :
    SSet.opObjEquiv (A.op.σ 0 x) = A.σ 0 (SSet.opObjEquiv x) := by
  have h : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ (0 : Fin 1) := by
    ext k; fin_cases k <;> rfl
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map φ.op (SSet.opObjEquiv x)) h

private theorem opObjEquiv_symm_σ_zero {A : SSet.{v}} (x : A _⦋0⦌) :
    A.op.σ 0 (SSet.opObjEquiv.symm x) = SSet.opObjEquiv.symm (A.σ 0 x) := by
  apply SSet.opObjEquiv.injective
  rw [opObjEquiv_σ_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem opObjEquiv_δ2 {A : SSet.{v}} (i : Fin 3) (s : A.op _⦋2⦌) :
    SSet.opObjEquiv (A.op.δ i s) = A.δ i.rev (SSet.opObjEquiv s) := by
  have h : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
    ext k; fin_cases i <;> fin_cases k <;> rfl
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ A.map φ.op (SSet.opObjEquiv s)) h

private theorem opObjEquiv_symm_δ2 {A : SSet.{v}} (i : Fin 3) (s : A _⦋2⦌) :
    A.op.δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (A.δ i.rev s) := by
  apply SSet.opObjEquiv.injective
  rw [opObjEquiv_δ2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Reverse an edge of `A.op` to an edge of `A`. -/
def edgeOpFlip {A : SSet.{v}} {x y : A.op _⦋0⦌} (e : A.op.Edge x y) :
    A.Edge (SSet.opObjEquiv y) (SSet.opObjEquiv x) :=
  Edge.mk (SSet.opObjEquiv e.edge)
    ((opObjEquiv_δ_zero e.edge).symm.trans (congrArg SSet.opObjEquiv e.tgt_eq))
    ((opObjEquiv_δ_one e.edge).symm.trans (congrArg SSet.opObjEquiv e.src_eq))

/-- Reverse an edge of `A` to an edge of `A.op`. -/
def edgeToOpFlip {A : SSet.{v}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    A.op.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  Edge.mk (SSet.opObjEquiv.symm e.edge)
    ((opObjEquiv_symm_δ_one e.edge).trans (congrArg SSet.opObjEquiv.symm e.tgt_eq))
    ((opObjEquiv_symm_δ_zero e.edge).trans (congrArg SSet.opObjEquiv.symm e.src_eq))

/-- The canonical functor `h(Aᵒᵖ) ⥤ (hA)ᵒᵖ`. -/
@[expose] def opHomotopyToOp (A : SSet.{v}) : A.op.HomotopyCategory ⥤ A.HomotopyCategoryᵒᵖ :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj A.op)
    (fun x ↦ op (HomotopyCategory.mk (X := A) (SSet.opObjEquiv x)))
    (fun e ↦ (homMk (edgeOpFlip (A := A) (Edge.ofTruncated e))).op)
    (fun x ↦ by
      have hid : edgeOpFlip (A := A) (Edge.ofTruncated (Truncated.Edge.id x)) =
          Edge.id (X := A) (SSet.opObjEquiv x) :=
        Edge.ext (opObjEquiv_σ_zero (A := A) x)
      rw [hid, HomotopyCategory.homMk_id]; rfl)
    (fun {x y z e f g} h ↦ by
      let c' : Edge.CompStruct (edgeOpFlip (A := A) (Edge.ofTruncated f))
          (edgeOpFlip (A := A) (Edge.ofTruncated e)) (edgeOpFlip (A := A) (Edge.ofTruncated g)) :=
        Edge.CompStruct.mk (SSet.opObjEquiv (X := A) h.simplex)
          ((opObjEquiv_δ2 (A := A) 0 h.simplex).symm.trans (congrArg (SSet.opObjEquiv (X := A)) h.d₀))
          ((opObjEquiv_δ2 (A := A) 2 h.simplex).symm.trans (congrArg (SSet.opObjEquiv (X := A)) h.d₂))
          ((opObjEquiv_δ2 (A := A) 1 h.simplex).symm.trans (congrArg (SSet.opObjEquiv (X := A)) h.d₁))
      exact congrArg Quiver.Hom.op (HomotopyCategory.homMk_comp_homMk c'))

/-- The inverse functor `(hA)ᵒᵖ ⥤ h(Aᵒᵖ)`. -/
@[expose] def opToOpHomotopy (A : SSet.{v}) : A.HomotopyCategoryᵒᵖ ⥤ A.op.HomotopyCategory :=
  (Truncated.HomotopyCategory.lift (V := (truncation 2).obj A)
    (fun x ↦ op (HomotopyCategory.mk (X := A.op) (SSet.opObjEquiv.symm x)))
    (fun e ↦ (homMk (edgeToOpFlip (A := A) (Edge.ofTruncated e))).op)
    (fun x ↦ by
      have hid : edgeToOpFlip (A := A) (Edge.ofTruncated (Truncated.Edge.id x)) =
          Edge.id (X := A.op) (SSet.opObjEquiv.symm x) :=
        Edge.ext (opObjEquiv_symm_σ_zero (A := A) x).symm
      rw [hid, HomotopyCategory.homMk_id]; rfl)
    (fun {x y z e f g} h ↦ by
      let c' : Edge.CompStruct (edgeToOpFlip (A := A) (Edge.ofTruncated f))
          (edgeToOpFlip (A := A) (Edge.ofTruncated e)) (edgeToOpFlip (A := A) (Edge.ofTruncated g)) :=
        Edge.CompStruct.mk ((SSet.opObjEquiv (X := A)).symm h.simplex)
          ((opObjEquiv_symm_δ2 (A := A) 2 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₀))
          ((opObjEquiv_symm_δ2 (A := A) 0 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₂))
          ((opObjEquiv_symm_δ2 (A := A) 1 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₁))
      exact congrArg Quiver.Hom.op (HomotopyCategory.homMk_comp_homMk c'))).leftOp

@[simp]
theorem opHomotopyToOp_obj_mk {A : SSet.{v}} (x : A.op _⦋0⦌) :
    (opHomotopyToOp A).obj (HomotopyCategory.mk x) =
      op (HomotopyCategory.mk (SSet.opObjEquiv x)) :=
  rfl

@[simp]
theorem opToOpHomotopy_obj_mk {A : SSet.{v}} (x : A _⦋0⦌) :
    (opToOpHomotopy A).obj (op (HomotopyCategory.mk x)) =
      HomotopyCategory.mk (SSet.opObjEquiv.symm x) :=
  rfl

theorem opHomotopyToOp_map_homMk {A : SSet.{v}} {x y : A.op _⦋0⦌} (e : A.op.Edge x y) :
    (opHomotopyToOp A).map (homMk e) = (homMk (edgeOpFlip e)).op :=
  Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj A.op)
    (fun x ↦ op (HomotopyCategory.mk (X := A) (SSet.opObjEquiv x)))
    (fun e ↦ (homMk (edgeOpFlip (A := A) (Edge.ofTruncated e))).op)
    _ _ e.toTruncated

theorem opToOpHomotopy_map_homMk {A : SSet.{v}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    (opToOpHomotopy A).map (homMk e).op = homMk (edgeToOpFlip e) := by
  unfold opToOpHomotopy
  exact congrArg Quiver.Hom.unop (Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj A)
    (fun x ↦ op (HomotopyCategory.mk (X := A.op) (SSet.opObjEquiv.symm x)))
    (fun e ↦ (homMk (edgeToOpFlip (A := A) (Edge.ofTruncated e))).op)
    (fun x ↦ by
      have hid : edgeToOpFlip (A := A) (Edge.ofTruncated (Truncated.Edge.id x)) =
          Edge.id (X := A.op) (SSet.opObjEquiv.symm x) :=
        Edge.ext (opObjEquiv_symm_σ_zero (A := A) x).symm
      rw [hid, HomotopyCategory.homMk_id]; rfl)
    (fun {x y z e f g} h ↦ by
      let c' : Edge.CompStruct (edgeToOpFlip (A := A) (Edge.ofTruncated f))
          (edgeToOpFlip (A := A) (Edge.ofTruncated e)) (edgeToOpFlip (A := A) (Edge.ofTruncated g)) :=
        Edge.CompStruct.mk ((SSet.opObjEquiv (X := A)).symm h.simplex)
          ((opObjEquiv_symm_δ2 (A := A) 2 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₀))
          ((opObjEquiv_symm_δ2 (A := A) 0 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₂))
          ((opObjEquiv_symm_δ2 (A := A) 1 h.simplex).trans (congrArg (SSet.opObjEquiv (X := A)).symm h.d₁))
      exact congrArg Quiver.Hom.op (HomotopyCategory.homMk_comp_homMk c'))
    e.toTruncated)

/-- The equivalence `h(Aᵒᵖ) ≌ (hA)ᵒᵖ`. -/
def opHomotopyEquiv (A : SSet.{v}) : A.op.HomotopyCategory ≌ A.HomotopyCategoryᵒᵖ where
  functor := opHomotopyToOp A
  inverse := opToOpHomotopy A
  unitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    induction x using HomotopyCategory.rec with
    | mk v =>
      change HomotopyCategory.mk v = HomotopyCategory.mk (SSet.opObjEquiv.symm (SSet.opObjEquiv v))
      rw [Equiv.symm_apply_apply])) (fun {x y} g ↦ by
      induction g using HomotopyCategory.hom_rec with
      | homMk e =>
        change homMk e ≫ eqToHom (congrArg HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv _).symm) =
          eqToHom (congrArg HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv _).symm) ≫
            (opToOpHomotopy A).map ((opHomotopyToOp A).map (homMk e))
        rw [opHomotopyToOp_map_homMk, opToOpHomotopy_map_homMk]
        have hgen : ∀ {u₁ v₁ u₂ v₂ : A.op _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
            (e₁ : A.op.Edge u₁ v₁) (e₂ : A.op.Edge u₂ v₂), e₁.edge = e₂.edge →
            homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hv) =
              eqToHom (congrArg HomotopyCategory.mk hu) ≫ homMk e₂ := by
          rintro _ _ _ _ rfl rfl e₁ e₂ he; rw [Edge.ext he]; simp
        exact hgen (Equiv.symm_apply_apply SSet.opObjEquiv _).symm
          (Equiv.symm_apply_apply SSet.opObjEquiv _).symm e (edgeToOpFlip (edgeOpFlip e))
          (Equiv.symm_apply_apply SSet.opObjEquiv e.edge).symm
      | comp g₁ g₂ ih₁ ih₂ =>
        simp only [Functor.id_obj, Functor.comp_obj, eqToIso.hom, Functor.id_map, Functor.comp_map,
          Functor.map_comp] at ih₁ ih₂ ⊢
        rw [Category.assoc, ih₂, ← Category.assoc, ih₁, Category.assoc])
  counitIso := NatIso.ofComponents (fun x ↦ eqToIso (by
    cases x with | op x =>
    induction x using HomotopyCategory.rec with
    | mk v =>
      change op (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm v))) =
        op (HomotopyCategory.mk v)
      rw [Equiv.apply_symm_apply])) (fun {x y} g ↦ by
      cases x with | op x =>
      cases y with | op y =>
      have hnat : ∀ {a b : A.HomotopyCategory} (f : b ⟶ a),
          (opToOpHomotopy A ⋙ opHomotopyToOp A).map f.op ≫
              (eqToIso (by
                induction b using HomotopyCategory.rec with
                | mk v =>
                  change op (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm v))) =
                    op (HomotopyCategory.mk v)
                  rw [Equiv.apply_symm_apply])).hom =
            (eqToIso (by
                induction a using HomotopyCategory.rec with
                | mk v =>
                  change op (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm v))) =
                    op (HomotopyCategory.mk v)
                  rw [Equiv.apply_symm_apply])).hom ≫ f.op := by
        intro a b f
        induction f using HomotopyCategory.hom_rec with
        | homMk e =>
          change (opHomotopyToOp A).map ((opToOpHomotopy A).map (homMk e).op) ≫
              eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) (Equiv.apply_symm_apply SSet.opObjEquiv _)) =
            eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) (Equiv.apply_symm_apply SSet.opObjEquiv _)) ≫
              (homMk e).op
          rw [opToOpHomotopy_map_homMk, opHomotopyToOp_map_homMk]
          have hgen : ∀ {u₁ v₁ u₂ v₂ : A _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
              (e₁ : A.Edge u₁ v₁) (e₂ : A.Edge u₂ v₂), e₁.edge = e₂.edge →
              (homMk e₁).op ≫ eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hu) =
                eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hv) ≫ (homMk e₂).op := by
            rintro _ _ _ _ rfl rfl e₁ e₂ he; rw [Edge.ext he]; simp
          exact hgen (Equiv.apply_symm_apply SSet.opObjEquiv _)
            (Equiv.apply_symm_apply SSet.opObjEquiv _) (edgeOpFlip (edgeToOpFlip e)) e
            (Equiv.apply_symm_apply SSet.opObjEquiv e.edge)
        | comp g₁ g₂ ih₁ ih₂ =>
          have hop : (g₁ ≫ g₂).op = g₂.op ≫ g₁.op := rfl
          simp only [Functor.comp_obj, eqToIso.hom, Functor.comp_map] at ih₁ ih₂ ⊢
          rw [hop, Functor.map_comp, Functor.map_comp, Category.assoc, ih₁, ← Category.assoc, ih₂,
            Category.assoc]
      exact hnat g.unop)
  functor_unitIso_comp x := by
    induction x using HomotopyCategory.rec with
    | mk v =>
      change (opHomotopyToOp A).map
          (eqToHom (congrArg HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv v).symm)) ≫
        eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w))
          (Equiv.apply_symm_apply SSet.opObjEquiv (SSet.opObjEquiv v))) = 𝟙 _
      rw [eqToHom_map, eqToHom_trans, eqToHom_refl]

/-! ### Section 2: `J_h`-closed sieves and the discrete presheaf `Ω_J` -/

section ClosedSieves

variable {C : SSet.{u}}

/-- A sieve `T` on `c ∈ hC` is *`J_h`-closed* if every arrow `g : d ⟶ c` whose pullback `T.pullback g`
is `J_h`-covering already belongs to `T`. -/
@[expose] def IsClosedSieve (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} (T : Sieve c) : Prop :=
  ∀ ⦃d : C.HomotopyCategory⦄ (g : d ⟶ c), T.pullback g ∈ J_h d → T.arrows g

/-- The `J_h`-closure of a sieve `T`. -/
@[expose] def closeSieve (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} (T : Sieve c) : Sieve c where
  arrows _ g := T.pullback g ∈ J_h _
  downward_closed {d e} {g} hg k := by
    have hpb : T.pullback (k ≫ g) = (T.pullback g).pullback k := by
      ext w h; simp [Sieve.pullback_apply, Category.assoc]
    rw [hpb]
    exact J_h.pullback_stable k hg

theorem isClosedSieve_closeSieve (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} (T : Sieve c) :
    IsClosedSieve J_h (closeSieve J_h T) := by
  intro d g hg
  change T.pullback g ∈ J_h d
  refine J_h.transitive hg (T.pullback g) fun e k hk ↦ ?_
  have hpb : (T.pullback g).pullback k = T.pullback (k ≫ g) := by
    ext w h; simp [Sieve.pullback_apply, Category.assoc]
  rw [hpb]
  exact hk

theorem isClosedSieve_top (J_h : GrothendieckTopology C.HomotopyCategory)
    (c : C.HomotopyCategory) :
    IsClosedSieve J_h (⊤ : Sieve c) :=
  fun _ _ _ ↦ trivial

theorem isClosedSieve_pullback (J_h : GrothendieckTopology C.HomotopyCategory)
    {c d : C.HomotopyCategory} {T : Sieve c} (hT : IsClosedSieve J_h T) (f : d ⟶ c) :
    IsClosedSieve J_h (T.pullback f) := by
  intro e g hg
  have hpb : (T.pullback f).pullback g = T.pullback (g ≫ f) := by
    ext w h; simp [Sieve.pullback_apply, Category.assoc]
  rw [hpb] at hg
  exact hT (g ≫ f) hg

/-- The discrete presheaf of `J_h`-closed sieves on `C.HomotopyCategory`. -/
@[expose] def closedSievePresheaf (J_h : GrothendieckTopology C.HomotopyCategory) :
    C.HomotopyCategoryᵒᵖ ⥤ Type u where
  obj c := { T : Sieve c.unop // IsClosedSieve J_h T }
  map f := ↾fun T ↦ ⟨T.val.pullback f.unop, isClosedSieve_pullback J_h T.property f.unop⟩
  map_id c := by
    ext T d g; simp
  map_comp f g := by
    ext T d h; simp [Sieve.pullback_apply, Category.assoc]

/-- A matching family of `J_h`-closed sieves on a sieve `S : Sieve c`. -/
abbrev ClosedSieveMatchingFamily (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} (S : Sieve c) : Type u :=
  { φ : ∀ ⦃d : C.HomotopyCategory⦄ (f : d ⟶ c), S.arrows f →
      { T : Sieve d // IsClosedSieve J_h T } //
    ∀ ⦃d₁ d₂ : C.HomotopyCategory⦄ (g : d₁ ⟶ d₂) (f : d₂ ⟶ c) (hf : S.arrows f),
      (φ (g ≫ f) (S.downward_closed hf g)).val = (φ f hf).val.pullback g }

/-- Restriction of a `J_h`-closed sieve on `c` to a matching family on `S : Sieve c`. -/
def closedSieveRestrict (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} (S : Sieve c) :
    (closedSievePresheaf J_h).obj (op c) → ClosedSieveMatchingFamily J_h S :=
  fun T ↦ ⟨fun _ f _ ↦ (closedSievePresheaf J_h).map f.op T, fun _ _ g f _ ↦ by
    ext w h; simp [closedSievePresheaf, Sieve.pullback_apply, Category.assoc]⟩

theorem closedSieveRestrict_bijective (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} {S : Sieve c} (hS : S ∈ J_h c) :
    Function.Bijective (closedSieveRestrict J_h S) := by
  constructor
  · intro T₁ T₂ h
    have hle : ∀ {A B : (closedSievePresheaf J_h).obj (op c)},
        closedSieveRestrict J_h S A = closedSieveRestrict J_h S B → A.val ≤ B.val := by
      intro A B hAB d g hg
      apply B.property g
      refine J_h.superset_covering (fun e k hk ↦ ?_) (J_h.pullback_stable g hS)
      have hfeq : A.val.pullback (k ≫ g) = B.val.pullback (k ≫ g) :=
        congrArg (fun m : ClosedSieveMatchingFamily J_h S ↦ (m.val (k ≫ g) hk).val) hAB
      have hA : (A.val.pullback (k ≫ g)).arrows (𝟙 e) := by
        simpa [Sieve.pullback_apply] using A.val.downward_closed hg k
      have hB : (B.val.pullback (k ≫ g)).arrows (𝟙 e) := hfeq ▸ hA
      simpa [Sieve.pullback_apply] using hB
    exact Subtype.ext (le_antisymm (hle h) (hle h.symm))
  · intro φ
    let R₀ : Sieve c :=
      { arrows := fun d g ↦ ∃ hg : S.arrows g, (φ.val g hg).val.arrows (𝟙 d)
        downward_closed := fun {d e} {g} ⟨hg, h1⟩ k ↦ by
          refine ⟨S.downward_closed hg k, ?_⟩
          have hcompat := φ.property k g hg
          have h2 : ((φ.val g hg).val.pullback k).arrows (𝟙 e) := by
            change (φ.val g hg).val.arrows (𝟙 e ≫ k)
            rw [Category.id_comp]
            simpa only [Category.comp_id] using (φ.val g hg).val.downward_closed h1 k
          exact hcompat.symm ▸ h2 }
    refine ⟨⟨closeSieve J_h R₀, isClosedSieve_closeSieve J_h R₀⟩, Subtype.ext ?_⟩
    funext d f hf
    apply Subtype.ext
    ext e k
    have hpb : R₀.pullback (k ≫ f) = (φ.val f hf).val.pullback k := by
      have hφ_eq : ∀ {w : C.HomotopyCategory} {a b : w ⟶ c} (hab : a = b)
          (ha : S.arrows a) (hb : S.arrows b), (φ.val a ha).val = (φ.val b hb).val := by
        rintro _ _ _ rfl _ _; rfl
      ext w m
      constructor
      · rintro ⟨hm, h1⟩
        have hcompat := φ.property (m ≫ k) f hf
        have h1' : (φ.val ((m ≫ k) ≫ f) (S.downward_closed hf (m ≫ k))).val.arrows (𝟙 w) :=
          (hφ_eq (Category.assoc m k f) _ hm).symm ▸ h1
        have h2 : ((φ.val f hf).val.pullback (m ≫ k)).arrows (𝟙 w) := hcompat ▸ h1'
        simpa [Sieve.pullback_apply] using h2
      · intro hmk
        have hmem : S.arrows (m ≫ k ≫ f) := by
          rw [← Category.assoc]; exact S.downward_closed hf (m ≫ k)
        refine ⟨hmem, ?_⟩
        have hcompat := φ.property (m ≫ k) f hf
        have h2 : ((φ.val f hf).val.pullback (m ≫ k)).arrows (𝟙 w) := by
          simpa [Sieve.pullback_apply] using hmk
        have h1' : (φ.val ((m ≫ k) ≫ f) (S.downward_closed hf (m ≫ k))).val.arrows (𝟙 w) :=
          hcompat.symm ▸ h2
        exact (hφ_eq (Category.assoc m k f) _ hmem) ▸ h1'
    change R₀.pullback (k ≫ f) ∈ J_h e ↔ (φ.val f hf).val.arrows k
    rw [hpb]
    exact ⟨fun h ↦ (φ.val f hf).property k h, fun hk ↦ by
      have htop : (φ.val f hf).val.pullback k = ⊤ := by
        ext w m; exact iff_of_true ((φ.val f hf).val.downward_closed hk m) trivial
      rw [htop]
      exact J_h.top_mem e⟩

theorem closedSieveRestrict_not_injective (J_h : GrothendieckTopology C.HomotopyCategory)
    {c : C.HomotopyCategory} {S : Sieve c} (hS : S ∉ J_h c) :
    ¬ Function.Injective (closedSieveRestrict J_h S) := by
  intro hinj
  let T₁ : (closedSievePresheaf J_h).obj (op c) := ⟨⊤, isClosedSieve_top J_h c⟩
  let T₂ : (closedSievePresheaf J_h).obj (op c) := ⟨closeSieve J_h S, isClosedSieve_closeSieve J_h S⟩
  have heq : closedSieveRestrict J_h S T₁ = closedSieveRestrict J_h S T₂ := by
    apply Subtype.ext
    funext d f hf
    apply Subtype.ext
    ext e k
    change (⊤ : Sieve c).arrows (k ≫ f) ↔ (closeSieve J_h S).arrows (k ≫ f)
    simp only [Sieve.top_apply, true_iff]
    change S.pullback (k ≫ f) ∈ J_h e
    have htop : S.pullback (k ≫ f) = ⊤ := by
      ext w m; exact iff_of_true (S.downward_closed (S.downward_closed hf k) m) trivial
    rw [htop]
    exact J_h.top_mem e
  have hT := congrArg (fun T : (closedSievePresheaf J_h).obj (op c) ↦ T.val.arrows (𝟙 c)) (hinj heq)
  have h1 : T₁.val.arrows (𝟙 c) := trivial
  have h2 : T₂.val.arrows (𝟙 c) := hT ▸ h1
  have hpb : S.pullback (𝟙 c) = S := by ext d g; simp
  exact hS (hpb ▸ h2)

end ClosedSieves

/-! ### Section 3: Locality test for `0`-truncated objects -/

private theorem simplicialGeometricWeakEquivalences_const_iff {A B : Type v} (φ : A → B) :
    simplicialGeometricWeakEquivalences ((Functor.const SimplexCategoryᵒᵖ).map (↾φ)) ↔
      Function.Bijective φ := by
  constructor
  · intro h
    have h0 := h.1
    have hnat : zerothHomotopyMap (toTop.map ((Functor.const SimplexCategoryᵒᵖ).map (↾φ))).hom ∘
        realizationComponentEquiv ((Functor.const SimplexCategoryᵒᵖ).obj A) =
        realizationComponentEquiv ((Functor.const SimplexCategoryᵒᵖ).obj B) ∘
          mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map (↾φ)) :=
      funext fun a ↦ (realizationComponentEquiv_naturality _ a).symm
    have hbijπ₀ : Function.Bijective (mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map (↾φ))) := by
      rw [← Function.Bijective.of_comp_iff'
        (realizationComponentEquiv ((Functor.const SimplexCategoryᵒᵖ).obj B)).bijective,
        ← hnat, Function.Bijective.of_comp_iff _
        (realizationComponentEquiv ((Functor.const SimplexCategoryᵒᵖ).obj A)).bijective]
      exact h0
    have hcomp : π₀DiscreteKanEquiv B ∘ mapπ₀ ((Functor.const SimplexCategoryᵒᵖ).map (↾φ)) =
        φ ∘ π₀DiscreteKanEquiv A := by
      funext x
      obtain ⟨a, rfl⟩ := π₀.mk_surjective x
      rfl
    rw [← Function.Bijective.of_comp_iff _ (π₀DiscreteKanEquiv A).bijective, ← hcomp,
      Function.Bijective.of_comp_iff' (π₀DiscreteKanEquiv B).bijective]
    exact hbijπ₀
  · intro hφ
    let e : A ≃ B := Equiv.ofBijective φ hφ
    let i : A ≅ B := e.toIso
    have hIso : IsIso ((Functor.const SimplexCategoryᵒᵖ).map (↾φ)) :=
      inferInstanceAs (IsIso ((Functor.const SimplexCategoryᵒᵖ).map i.hom))
    exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem isEquivalenceEdge_spaces_iff_bijective_mapπ₀_of_zero_truncated
    (f : (Δ[1] : SSet.{v + 1}) ⟶ spaces.{v})
    (hsrc : IsHomotopyTruncated 0 (spaces.vertexEquiv (edgeSource f)).obj)
    (htgt : IsHomotopyTruncated 0 (spaces.vertexEquiv (edgeTarget f)).obj) :
    IsEquivalenceEdge f ↔
      Function.Bijective (mapπ₀ (spacesHom (Edge.mk' (SSet.yonedaEquiv f))).hom) := by
  let e := Edge.mk' (SSet.yonedaEquiv f)
  let A : KanCat.{v} := spaces.vertexEquiv (spaces.{v}.δ 1 (SSet.yonedaEquiv f))
  let B : KanCat.{v} := spaces.vertexEquiv (spaces.{v}.δ 0 (SSet.yonedaEquiv f))
  have : A.obj.KanComplex := A.property
  have : B.obj.KanComplex := B.property
  let g : A ⟶ B := spacesHom e
  have hweq : IsEquivalenceEdge f ↔ simplicialGeometricWeakEquivalences g.hom := by
    have hgen : ∀ {x y : spaces.{v} _⦋0⦌} (e' : spaces.{v}.Edge x y),
        IsIso (homMk e') ↔ IsIso (homMk (spacesEdgeOfHom (spacesHom e'))) := by
      intro x y e'
      obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
      obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
      rw [spacesEdgeOfHom_spacesHom]
    change IsIso (homMk e) ↔ _
    rw [hgen e, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
      ← isTruncatedMorphism_spacesEdge_iff, isTruncatedMorphism_neg_two_iff_isIso,
      spacesEdge_eq_spacesEdgeOfHom]
    rfl
  rw [hweq]
  have hsrc' : IsHomotopyTruncated 0 A.obj := by
    dsimp only [A]; rw [edge_δ_one f]; exact hsrc
  have htgt' : IsHomotopyTruncated 0 B.obj := by
    dsimp only [B]; rw [edge_δ_zero f]; exact htgt
  have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ A.obj) : SSet.{v}) := kanComplex_const _
  have : SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj (π₀ B.obj) : SSet.{v}) := kanComplex_const _
  have hA' : IsIso (toKanHomotopyCategory.map (componentLabel A.obj)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (isHomotopyTruncated_zero_iff_componentLabel.1 hsrc')
  have hB' : IsIso (toKanHomotopyCategory.map (componentLabel B.obj)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (isHomotopyTruncated_zero_iff_componentLabel.1 htgt')
  have hcomm : g.hom ≫ componentLabel B.obj =
      componentLabel A.obj ≫ (Functor.const SimplexCategoryᵒᵖ).map (↾mapπ₀ g.hom) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    have hL : (g.hom ≫ componentLabel B.obj).app d s =
        π₀.mk (B.obj.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (g.hom.app d s)) := rfl
    have hR : (componentLabel A.obj ≫ (Functor.const SimplexCategoryᵒᵖ).map (↾mapπ₀ g.hom)).app d s =
        mapπ₀ g.hom (π₀.mk (A.obj.map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)) := rfl
    rw [hL, hR, mapπ₀_mk, ← g.hom.naturality_apply]
  have h23 : simplicialGeometricWeakEquivalences g.hom ↔
      simplicialGeometricWeakEquivalences ((Functor.const SimplexCategoryᵒᵖ).map (↾mapπ₀ g.hom)) := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have hcomm' := congrArg toKanHomotopyCategory.map hcomm
    rw [Functor.map_comp, Functor.map_comp] at hcomm'
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (componentLabel B.obj)), hcomm',
      isIso_comp_left_iff]
  exact h23.trans (simplicialGeometricWeakEquivalences_const_iff (mapπ₀ g.hom))

private theorem isHomotopyTruncated_zero_printedYoneda_eval_of_truncated
    {D : SSet.{v}} [D.Quasicategory] {z : D _⦋0⦌} (hz : IsTruncatedObject 0 z) (w : D _⦋0⦌) :
    IsHomotopyTruncated 0
      (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))
        spaces.{v}).app (op ⦋0⦌) (printedYonedaVertex (SSet.opObjEquiv.symm w)))).obj := by
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let d := SSet.opObjEquiv.symm z
  let u := SSet.opObjEquiv.symm w
  have hval : (spaces.vertexEquiv ((evalAtVertex (printedYonedaEvaluationVertex d) spaces.{v}).app (op ⦋0⦌)
      (printedYonedaVertex u))).obj =
      (printedYonedaObject d ⟶[SSet.{v}] printedYonedaObject u) := by
    have h1 := printedYonedaPresheaf_vertex (A := D.op) u d
    have h2 : (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{v}).app (op ⦋0⦌)
        (printedYonedaVertex u) =
        (printedYonedaPresheaf u).app (op ⦋0⦌) (printedYonedaEvaluationVertex d) := by
      rw [printedYonedaPresheaf_asVertex u]
      exact eval_functionSpaceVertex (printedYonedaPresheaf u) (printedYonedaEvaluationVertex d)
    rw [h2]
    exact h1
  rw [hval]
  have hrm : IsHomotopyTruncated 0 (rightMappingSpace (C := D.op) d u) :=
    (isHomotopyTruncated_rightMappingSpace_op_iff w z 0).2 (hz w)
  have hproj : simplicialGeometricWeakEquivalences
      ((LeanFormalizations.Quasicategories.rightMappingRealizationProjection
        coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves).app
        (rightMappingSpace (C := D.op) d u)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (LeanFormalizations.Quasicategories.isIso_map_rightMappingRealizationProjection
        coherentRealizationObjectsIso coherentRealizationStdSimplexIso coherentRightMapping_preserves _)
  have hqrm : IsHomotopyTruncated 0 (rightMappingRealization.obj (rightMappingSpace (C := D.op) d u)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence hproj 0).2 hrm
  have hcomp : simplicialGeometricWeakEquivalences (rightMappingComparison (X := D.op) d u) :=
    forall_simplicialGeometricWeakEquivalences_rightMappingComparison D.op d u
  have hreal : IsHomotopyTruncated 0
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
        coherentRealization coherentRealizationObjectsIso d u) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence hcomp 0).1 hqrm
  have hcg : simplicialGeometricWeakEquivalences
      ((cgEnrichmentAdjunction.unit.app (coherentRealization.obj D.op)).map
        (coherentRealizationObjectsIso.inv.app D.op d)
        (coherentRealizationObjectsIso.inv.app D.op u)) :=
    (JoyalBergner.bergnerKanReplacement_unit_weakEquivalence (coherentRealization.obj D.op)).1 _ _
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence hcg 0).1 hreal

private theorem edgeOp_yonedaEquiv {D : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ D) :
    SSet.yonedaEquiv (edgeOp f) = SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  unfold edgeOp
  exact LeanFormalizations.Quasicategories.yonedaEquiv_map_op f

private theorem edgeOp_src_eq {D : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ D) :
    edgeSource (edgeOp f) = SSet.opObjEquiv.symm (edgeTarget f) := by
  have h1 : (D.op).δ 1 (SSet.yonedaEquiv (edgeOp f)) = edgeSource (edgeOp f) := edge_δ_one (edgeOp f)
  have h2 : D.δ 0 (SSet.yonedaEquiv f) = edgeTarget f := edge_δ_zero f
  rw [← h1, edgeOp_yonedaEquiv, opObjEquiv_symm_δ_one, h2]

private theorem edgeOp_tgt_eq {D : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ D) :
    edgeTarget (edgeOp f) = SSet.opObjEquiv.symm (edgeSource f) := by
  have h1 : (D.op).δ 0 (SSet.yonedaEquiv (edgeOp f)) = edgeTarget (edgeOp f) := edge_δ_zero (edgeOp f)
  have h2 : D.δ 1 (SSet.yonedaEquiv f) = edgeSource f := edge_δ_one f
  rw [← h1, edgeOp_yonedaEquiv, opObjEquiv_symm_δ_zero, h2]

/-- **Discrete locality criterion.** For a `0`-truncated object `z` of a quasicategory `D` and an
arrow `f : Δ[1] ⟶ D`, `representedEdge z f` is an equivalence in `spaces` if and only if
precomposition by `homMk (edgeOfMap f)` is bijective on `Hom_{hD}(-, z)`. -/
theorem isEquivalenceEdge_representedEdge_iff_bijective_precomp {D : SSet.{v}} [D.Quasicategory]
    {z : D _⦋0⦌} (hz : IsTruncatedObject 0 z) (f : (Δ[1] : SSet.{v}) ⟶ D) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z f) ↔
      Function.Bijective (fun g : HomotopyCategory.mk (edgeTarget f) ⟶ HomotopyCategory.mk z ↦
        homMk (edgeOfMap f) ≫ g) := by
  let ev : presheaves D.op ⟶ spaces.{v} :=
    evalAtVertex (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)) spaces.{v}
  have hrep : LocalEquivalences.representedEdge z f = printedYonedaEdge (edgeOp f) ≫ ev := by
    unfold LocalEquivalences.representedEdge LocalEquivalences.representedBy printedYonedaEdge
    simp [Category.assoc, ev]
  rw [hrep]
  have hsrc_eq : edgeSource (printedYonedaEdge (edgeOp f) ≫ ev) =
      ev.app (op ⦋0⦌) (printedYonedaVertex (SSet.opObjEquiv.symm (edgeTarget f))) := by
    have h1 : edgeSource (printedYonedaEdge (edgeOp f) ≫ ev) =
        ev.app (op ⦋0⦌) (edgeSource (printedYonedaEdge (edgeOp f))) := rfl
    rw [h1, printedYonedaEdge_source, edgeOp_src_eq]
  have htgt_eq : edgeTarget (printedYonedaEdge (edgeOp f) ≫ ev) =
      ev.app (op ⦋0⦌) (printedYonedaVertex (SSet.opObjEquiv.symm (edgeSource f))) := by
    have h1 : edgeTarget (printedYonedaEdge (edgeOp f) ≫ ev) =
        ev.app (op ⦋0⦌) (edgeTarget (printedYonedaEdge (edgeOp f))) := rfl
    rw [h1, printedYonedaEdge_target, edgeOp_tgt_eq]
  have hsrc : IsHomotopyTruncated 0
      (spaces.vertexEquiv (edgeSource (printedYonedaEdge (edgeOp f) ≫ ev))).obj := by
    rw [hsrc_eq]
    exact isHomotopyTruncated_zero_printedYoneda_eval_of_truncated hz (edgeTarget f)
  have htgt : IsHomotopyTruncated 0
      (spaces.vertexEquiv (edgeTarget (printedYonedaEdge (edgeOp f) ≫ ev))).obj := by
    rw [htgt_eq]
    exact isHomotopyTruncated_zero_printedYoneda_eval_of_truncated hz (edgeSource f)
  rw [isEquivalenceEdge_spaces_iff_bijective_mapπ₀_of_zero_truncated _ hsrc htgt,
    bijective_mapπ₀_printedYoneda_eval_edge_iff (SSet.opObjEquiv.symm z) (edgeOp f)]
  have hsrc_op := edgeOp_src_eq f
  have htgt_op := edgeOp_tgt_eq f
  have hobj_z : (opHomotopyToOp D).obj (HomotopyCategory.mk (SSet.opObjEquiv.symm z)) =
      op (HomotopyCategory.mk z) := by
    rw [opHomotopyToOp_obj_mk, Equiv.apply_symm_apply]
  have hobj_src : (opHomotopyToOp D).obj (HomotopyCategory.mk (edgeSource (edgeOp f))) =
      op (HomotopyCategory.mk (edgeTarget f)) := by
    rw [opHomotopyToOp_obj_mk, hsrc_op, Equiv.apply_symm_apply]
  have hobj_tgt : (opHomotopyToOp D).obj (HomotopyCategory.mk (edgeTarget (edgeOp f))) =
      op (HomotopyCategory.mk (edgeSource f)) := by
    rw [opHomotopyToOp_obj_mk, htgt_op, Equiv.apply_symm_apply]
  let ff := (opHomotopyEquiv D).fullyFaithfulFunctor
  let e1 : (HomotopyCategory.mk (SSet.opObjEquiv.symm z) ⟶
        HomotopyCategory.mk (edgeSource (edgeOp f))) ≃
      (HomotopyCategory.mk (edgeTarget f) ⟶ HomotopyCategory.mk z) :=
    ff.homEquiv.trans
      ((Iso.homCongr (eqToIso hobj_z) (eqToIso hobj_src)).trans
        (opEquiv (op (HomotopyCategory.mk z)) (op (HomotopyCategory.mk (edgeTarget f)))))
  let e2 : (HomotopyCategory.mk (SSet.opObjEquiv.symm z) ⟶
        HomotopyCategory.mk (edgeTarget (edgeOp f))) ≃
      (HomotopyCategory.mk (edgeSource f) ⟶ HomotopyCategory.mk z) :=
    ff.homEquiv.trans
      ((Iso.homCongr (eqToIso hobj_z) (eqToIso hobj_tgt)).trans
        (opEquiv (op (HomotopyCategory.mk z)) (op (HomotopyCategory.mk (edgeSource f)))))
  have hsq : e2 ∘ (fun g ↦ g ≫ homMk (edgeOfMap (edgeOp f))) =
      (fun g ↦ homMk (edgeOfMap f) ≫ g) ∘ e1 := by
    funext g
    simp only [Function.comp_apply, e1, e2, Equiv.trans_apply,
      Functor.FullyFaithful.homEquiv_apply, opEquiv, Equiv.coe_fn_mk]
    change (eqToHom hobj_z.symm ≫ (opHomotopyToOp D).map (g ≫ homMk (edgeOfMap (edgeOp f))) ≫
        eqToHom hobj_tgt).unop =
      homMk (edgeOfMap f) ≫ (eqToHom hobj_z.symm ≫ (opHomotopyToOp D).map g ≫ eqToHom hobj_src).unop
    rw [Functor.map_comp, opHomotopyToOp_map_homMk]
    have hedge : eqToHom hobj_src.symm ≫
        (homMk (edgeOpFlip (edgeOfMap (edgeOp f)))).op ≫
        eqToHom hobj_tgt = (homMk (edgeOfMap f)).op := by
      have hgen : ∀ {u₁ v₁ u₂ v₂ : D _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
          (a : D.Edge u₁ v₁) (b : D.Edge u₂ v₂), a.edge = b.edge →
          eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hv.symm) ≫
            (homMk a).op ≫
            eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hu) = (homMk b).op := by
        rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
      refine hgen
        (by change SSet.opObjEquiv (edgeTarget (edgeOp f)) = edgeSource f; rw [htgt_op, Equiv.apply_symm_apply])
        (by change SSet.opObjEquiv (edgeSource (edgeOp f)) = edgeTarget f; rw [hsrc_op, Equiv.apply_symm_apply])
        (edgeOpFlip (edgeOfMap (edgeOp f))) (edgeOfMap f) ?_
      change SSet.opObjEquiv (SSet.yonedaEquiv (edgeOp f)) = SSet.yonedaEquiv f
      rw [edgeOp_yonedaEquiv, Equiv.apply_symm_apply]
    have hmid : eqToHom hobj_z.symm ≫
          ((opHomotopyToOp D).map g ≫ (homMk (edgeOpFlip (edgeOfMap (edgeOp f)))).op) ≫
          eqToHom hobj_tgt =
        (eqToHom hobj_z.symm ≫ (opHomotopyToOp D).map g ≫ eqToHom hobj_src) ≫
          (homMk (edgeOfMap f)).op := by
      rw [← hedge]
      simp
    rw [hmid]
    rfl
  rw [← Function.Bijective.of_comp_iff' e2.bijective, hsq,
    Function.Bijective.of_comp_iff _ e1.bijective]

/-! ### Section 4: The discrete sheaf `Ω_J` and HTT Lemma 6.2.2.16 -/

private theorem closedSieveULFunctor_eval_obj_idx {C : SSet.{u}} (d : C _⦋0⦌) :
    (opHomotopyToOp C).obj ((uliftHomotopyFunctorInv C.op).obj
        (HomotopyCategory.mk (printedYonedaEvaluationVertex d))) =
      op (HomotopyCategory.mk d) := by
  change op (HomotopyCategory.mk (SSet.opObjEquiv (SSet.opObjEquiv.symm d))) = _
  rw [Equiv.apply_symm_apply]

section DiscreteSheaf

variable {C : SSet.{u}} [C.Quasicategory]

private theorem exists_edge_homMk {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, homMk e = g :=
  LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g

/-- The functor `(UL(Cᵒᵖ)).HomotopyCategory ⥤ Type u` of `J`-closed sieves. -/
def closedSieveULFunctor (J : InfinityGrothendieckTopology C) :
    (SSet.uliftFunctor.{u + 1, u}.obj C.op).HomotopyCategory ⥤ Type u :=
  uliftHomotopyFunctorInv C.op ⋙ opHomotopyToOp C ⋙
    closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)

/-- The diagram `UL(Cᵒᵖ) ⟶ spaces.{u}` of discrete spaces of `J`-closed sieves. -/
def closedSieveDiagram (J : InfinityGrothendieckTopology C) :
    SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u} :=
  nerveAdjunction.unit.app (SSet.uliftFunctor.{u + 1, u}.obj C.op) ≫
    discreteSpacesDiagram (closedSieveULFunctor J)

/-- The discrete presheaf `Ω_J ∈ presheaves C` of `J`-closed sieves. -/
def closedSieveDiscretePresheaf (J : InfinityGrothendieckTopology C) :
    (presheaves C) _⦋0⦌ :=
  functionSpaceVertexEquiv (SSet.uliftFunctor.{u + 1, u}.obj C.op) spaces.{u}
    (closedSieveDiagram J)

private theorem closedSieveDiagram_edge (J : InfinityGrothendieckTopology C)
    {x y : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌} (e : Edge x y) :
    (e.map (closedSieveDiagram J)).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map ((closedSieveULFunctor J).map (homMk e)))).edge := by
  change discreteSpaces.app _
      (((nerveAdjunction.unit.app _).app _ e.edge) ⋙ closedSieveULFunctor J) = _
  rw [unit_edge]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (((ComposableArrows.mk₁ (homMk e) : ComposableArrows _ 1) ⋙
        closedSieveULFunctor J) ⋙ discreteKanFunctor) =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp))

private theorem closedSieveDiagram_vertex (J : InfinityGrothendieckTopology C)
    (x : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌) :
    (closedSieveDiagram J).app (op ⦋0⦌) x =
      spaces.ofKan (discreteKan ((closedSieveULFunctor J).obj (HomotopyCategory.mk x))) :=
  ((Edge.id x).map (closedSieveDiagram J)).src_eq.symm.trans
    ((congrArg _ (closedSieveDiagram_edge J (Edge.id x))).trans (Edge.src_eq _))

/-- `Ω_J` is a `0`-truncated object of `presheaves C`. -/
theorem isTruncatedObject_closedSieveDiscretePresheaf (J : InfinityGrothendieckTopology C) :
    IsTruncatedObject 0 (closedSieveDiscretePresheaf J) :=
  isTruncatedObject_functionSpaceVertexEquiv (closedSieveDiagram J) fun x ↦ by
    rw [closedSieveDiagram_vertex]
    exact isTruncatedObject_ofKan_discreteKan _

private theorem closedSieveULFunctor_eval_obj (J : InfinityGrothendieckTopology C) (d : C _⦋0⦌) :
    (closedSieveULFunctor J).obj (HomotopyCategory.mk (printedYonedaEvaluationVertex d)) =
      (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj
        (op (HomotopyCategory.mk d)) :=
  congrArg (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj
    (closedSieveULFunctor_eval_obj_idx d)

private theorem closedSieveULFunctor_eval_map (J : InfinityGrothendieckTopology C)
    {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
    (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
      (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁))
    (he : e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge))
    (T : (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj
      (op (HomotopyCategory.mk d₂))) :
    (Equiv.cast (closedSieveULFunctor_eval_obj J d₁))
      ((closedSieveULFunctor J).map (homMk e)
        ((Equiv.cast (closedSieveULFunctor_eval_obj J d₂)).symm T)) =
    (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).map (homMk g).op T := by
  let e_down : C.op.Edge (SSet.opObjEquiv.symm d₂) (SSet.opObjEquiv.symm d₁) :=
    edgeToOpFlip g
  have he_inv : (uliftHomotopyFunctorInv C.op).map (homMk e) = homMk e_down :=
    congrArg homMk (Edge.ext (congrArg ULift.down he))
  have hop : (opHomotopyToOp C).map (homMk e_down) =
      eqToHom (closedSieveULFunctor_eval_obj_idx d₂) ≫
      (homMk g).op ≫
      eqToHom (closedSieveULFunctor_eval_obj_idx d₁).symm := by
    rw [opHomotopyToOp_map_homMk]
    have hgen : ∀ {u₁ v₁ u₂ v₂ : C _⦋0⦌} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (a : C.Edge u₁ v₁) (b : C.Edge u₂ v₂), a.edge = b.edge →
        (homMk a).op =
          eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hv) ≫
            (homMk b).op ≫
            eqToHom (congrArg (fun w ↦ op (HomotopyCategory.mk w)) hu.symm) := by
      rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
    exact hgen (Equiv.apply_symm_apply SSet.opObjEquiv d₁)
      (Equiv.apply_symm_apply SSet.opObjEquiv d₂) (edgeOpFlip e_down) g
      (Equiv.apply_symm_apply SSet.opObjEquiv g.edge)
  have hcast : ∀ {X Y : C.HomotopyCategoryᵒᵖ} (h : X = Y)
      (q : (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj X),
      Equiv.cast (congrArg (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj h) q =
        (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).map (eqToHom h) q := by
    rintro _ _ rfl _; simp
  have hcast_symm : ∀ {X Y : C.HomotopyCategoryᵒᵖ} (h : X = Y)
      (q : (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj Y),
      (Equiv.cast (congrArg (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj h)).symm q =
        (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).map (eqToHom h.symm) q := by
    rintro _ _ rfl _; simp
  change Equiv.cast (congrArg (closedSievePresheaf _).obj (closedSieveULFunctor_eval_obj_idx d₁))
      ((closedSievePresheaf _).map ((opHomotopyToOp C).map
        ((uliftHomotopyFunctorInv C.op).map (homMk e)))
        ((Equiv.cast (congrArg (closedSievePresheaf _).obj (closedSieveULFunctor_eval_obj_idx d₂))).symm T)) = _
  rw [he_inv, hop, hcast (closedSieveULFunctor_eval_obj_idx d₁),
    hcast_symm (closedSieveULFunctor_eval_obj_idx d₂)]
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  simp

private def evalClosedSievePt (J : InfinityGrothendieckTopology C) (d : C _⦋0⦌) :
    π₀ (spaces.vertexEquiv ((closedSieveDiagram J).app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
      (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj
        (op (HomotopyCategory.mk d)) :=
  (discretePointEquiv (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d))).trans
    (Equiv.cast (closedSieveULFunctor_eval_obj J d))

private theorem evalClosedSievePt_nat (J : InfinityGrothendieckTopology C)
    {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
    (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
      (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁))
    (he : e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge))
    (q : π₀ (spaces.vertexEquiv ((closedSieveDiagram J).app (op ⦋0⦌) (printedYonedaEvaluationVertex d₂))).obj) :
    evalClosedSievePt J d₁ (spacesπ₀.map (homMk (e.map (closedSieveDiagram J))) q) =
      (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).map (homMk g).op
        (evalClosedSievePt J d₂ q) := by
  dsimp only [evalClosedSievePt, Equiv.trans_apply]
  rw [spacesπ₀_map_homMk (e.map (closedSieveDiagram J)) q]
  have h1 := discretePointEquiv_map
    (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d₂))
    (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d₁))
    ((closedSieveULFunctor J).map (homMk e))
    (e.map (closedSieveDiagram J)) (closedSieveDiagram_edge J e) q
  rw [h1]
  have h2 := closedSieveULFunctor_eval_map J g e he
    (Equiv.cast (closedSieveULFunctor_eval_obj J d₂)
      (discretePointEquiv (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d₂)) q))
  simpa only [Equiv.symm_apply_apply] using h2

private def mkOpEdge {d₁ d₂ : C _⦋0⦌} (g_edge : C.Edge d₁ d₂) :
    (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
      (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁) :=
  Edge.mk (ULift.up.{u + 1} (SSet.opObjEquiv.symm g_edge.edge))
    (by
      apply ULift.ext
      exact (opObjEquiv_symm_δ_one g_edge.edge).trans (congrArg SSet.opObjEquiv.symm g_edge.tgt_eq))
    (by
      apply ULift.ext
      exact (opObjEquiv_symm_δ_zero g_edge.edge).trans (congrArg SSet.opObjEquiv.symm g_edge.src_eq))

private theorem homTargetClosedSieve_equiv (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (b : SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u})
    (eTgt : ∀ d : C _⦋0⦌,
      π₀ (spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c))
    (hTgt_nat : ∀ {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
      (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
        (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁)),
      e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge) →
      ∀ y, eTgt d₁ (spacesπ₀.map (homMk (e.map b)) y) = homMk g ≫ eTgt d₂ y) :
    let J_h := infinityGrothendieckTopologyEquivHomotopy C J
    let K := SSet.uliftFunctor.{u + 1, u}.obj C.op
    let ω := closedSieveDiagram J
    ∃ e : (HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} b) ⟶
          HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) ≃
        (closedSievePresheaf J_h).obj (op (HomotopyCategory.mk c)),
      ∀ (e_g : Edge (X := (ihom K).obj spaces.{u})
          (functionSpaceVertexEquiv K spaces.{u} b) (functionSpaceVertexEquiv K spaces.{u} ω))
        (d : C _⦋0⦌) (y),
        evalClosedSievePt J d (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d))) y) =
          (closedSievePresheaf J_h).map (eTgt d y).op (e (homMk e_g)) := by
  intro J_h K ω
  have hω_trunc : ∀ x, IsTruncatedObject 0 (ω.app (op ⦋0⦌) x) := fun x ↦ by
    rw [closedSieveDiagram_vertex]; exact isTruncatedObject_ofKan_discreteKan _
  let toTgtFun (g : HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} b) ⟶
      HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) :
      (closedSievePresheaf J_h).obj (op (HomotopyCategory.mk c)) :=
    let e_g := (exists_edge_homMk g).choose
    evalClosedSievePt J c (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex c)))
      ((eTgt c).symm (𝟙 (HomotopyCategory.mk c))))
  have htoTgt_edge : ∀ (e_g : Edge (X := (ihom K).obj spaces.{u})
      (functionSpaceVertexEquiv K spaces.{u} b) (functionSpaceVertexEquiv K spaces.{u} ω)),
      toTgtFun (homMk e_g) =
        evalClosedSievePt J c (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex c)))
          ((eTgt c).symm (𝟙 (HomotopyCategory.mk c)))) := by
    intro e_g
    dsimp only [toTgtFun]
    have hspec := (exists_edge_homMk (homMk e_g)).choose_spec
    rw [homMk_functionSpaceEdgeValue_eq hspec]
  have htoTgt_val : ∀ (e_g : Edge (X := (ihom K).obj spaces.{u})
      (functionSpaceVertexEquiv K spaces.{u} b) (functionSpaceVertexEquiv K spaces.{u} ω))
      (d : C _⦋0⦌) (y),
      evalClosedSievePt J d (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d))) y) =
        (closedSievePresheaf J_h).map (eTgt d y).op (toTgtFun (homMk e_g)) := by
    intro e_g d y
    rw [htoTgt_edge]
    obtain ⟨g_edge, hg_edge⟩ := exists_edge_homMk (eTgt d y)
    let e_K := mkOpEdge g_edge
    have hy_eq : y = spacesπ₀.map (homMk (e_K.map b)) ((eTgt c).symm (𝟙 (HomotopyCategory.mk c))) := by
      apply (eTgt d).injective
      rw [hTgt_nat g_edge e_K rfl, Equiv.apply_symm_apply, Category.comp_id, hg_edge]
    have hstep : evalClosedSievePt J d (spacesπ₀.map
        (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d))) y) =
        (closedSievePresheaf J_h).map (homMk g_edge).op
          (evalClosedSievePt J c (spacesπ₀.map
            (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex c)))
            ((eTgt c).symm (𝟙 (HomotopyCategory.mk c))))) := by
      rw [hy_eq, ← Functor.map_comp_apply,
        functionSpaceEdgeValue_naturality e_g e_K, Functor.map_comp_apply,
        evalClosedSievePt_nat J g_edge e_K rfl]
    exact hstep.trans (by rw [hg_edge])
  refine ⟨Equiv.ofBijective toTgtFun ⟨?_, ?_⟩, htoTgt_val⟩
  · intro g₁ g₂ h
    obtain ⟨e₁, rfl⟩ := exists_edge_homMk g₁
    obtain ⟨e₂, rfl⟩ := exists_edge_homMk g₂
    apply homMk_eq_of_functionSpaceEdgeValue hω_trunc
    intro x
    obtain ⟨x₀⟩ := x
    let d : C _⦋0⦌ := SSet.opObjEquiv x₀
    have hx_eq : (⟨x₀⟩ : K _⦋0⦌) = printedYonedaEvaluationVertex d := by
      apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x₀).symm
    rw [hx_eq]
    apply (bijective_spacesπ₀_map (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d))).1
    funext y
    apply (evalClosedSievePt J d).injective
    rw [htoTgt_val e₁ d y, htoTgt_val e₂ d y, h]
  · intro T
    have ht_exists : ∀ x : K _⦋0⦌, ∃ t : HomotopyCategory.mk (b.app (op ⦋0⦌) x) ⟶
        HomotopyCategory.mk (ω.app (op ⦋0⦌) x),
        ∀ (d : C _⦋0⦌) (hx : x = printedYonedaEvaluationVertex d)
          (y : π₀ (spaces.vertexEquiv (b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj),
          evalClosedSievePt J d (spacesπ₀.map
            (eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (b.app (op ⦋0⦌) v)) hx.symm) ≫
              t ≫ eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx)) y) =
            (closedSievePresheaf J_h).map (eTgt d y).op T := by
      intro x
      obtain ⟨x₀⟩ := x
      let d : C _⦋0⦌ := SSet.opObjEquiv x₀
      have hx₀ : (⟨x₀⟩ : K _⦋0⦌) = printedYonedaEvaluationVertex d := by
        apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x₀).symm
      obtain ⟨t0, ht0⟩ := (bijective_spacesπ₀_map (x := b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))
        (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d))).2
          (fun y ↦ (evalClosedSievePt J d).symm ((closedSievePresheaf J_h).map (eTgt d y).op T))
      refine ⟨eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (b.app (op ⦋0⦌) v)) hx₀) ≫ t0 ≫
          eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx₀.symm),
        fun d' hx' y ↦ ?_⟩
      have hdd' : d = d' := by
        have := congrArg (fun v : K _⦋0⦌ ↦ SSet.opObjEquiv v.down) (hx₀.symm.trans hx')
        simpa [d, printedYonedaEvaluationVertex] using this
      subst hdd'
      have htr : eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (b.app (op ⦋0⦌) v)) hx'.symm) ≫
          (eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (b.app (op ⦋0⦌) v)) hx₀) ≫ t0 ≫
            eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx₀.symm)) ≫
          eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx') = t0 := by simp
      rw [htr]
      have hty : spacesπ₀.map t0 y =
          (evalClosedSievePt J d).symm ((closedSievePresheaf J_h).map (eTgt d y).op T) :=
        congrFun ht0 y
      rw [hty, Equiv.apply_symm_apply]
    choose t ht using ht_exists
    have htnat_gen : ∀ {x y : K _⦋0⦌} (e_K : K.Edge x y) {d₂ d₁ : C _⦋0⦌}
        (hx : x = printedYonedaEvaluationVertex d₂) (hy : y = printedYonedaEvaluationVertex d₁),
        homMk (e_K.map b) ≫ t y = t x ≫ homMk (e_K.map ω) := by
      rintro _ _ e_K d₂ d₁ rfl rfl
      let g_edge : C.Edge d₁ d₂ := edgeOpFlip (Edge.mk e_K.edge.down (congrArg ULift.down e_K.src_eq)
        (congrArg ULift.down e_K.tgt_eq))
      have he_K : e_K.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g_edge.edge) := by
        apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv e_K.edge.down).symm
      apply (bijective_spacesπ₀_map (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d₁))).1
      funext q
      apply (evalClosedSievePt J d₁).injective
      simp only [Functor.map_comp, types_comp_apply]
      have hL := ht (printedYonedaEvaluationVertex d₁) d₁ rfl (spacesπ₀.map (homMk (e_K.map b)) q)
      have hR := ht (printedYonedaEvaluationVertex d₂) d₂ rfl q
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL hR
      rw [hL, hTgt_nat g_edge e_K he_K q, evalClosedSievePt_nat J g_edge e_K he_K, hR]
      change (closedSievePresheaf J_h).map (homMk g_edge ≫ eTgt d₂ q).op T =
        (closedSievePresheaf J_h).map (homMk g_edge).op ((closedSievePresheaf J_h).map (eTgt d₂ q).op T)
      rw [op_comp, Functor.map_comp, types_comp_apply]
    have htnat : ∀ ⦃x y : K _⦋0⦌⦄ (e_K : K.Edge x y),
        homMk (e_K.map b) ≫ t y = t x ≫ homMk (e_K.map ω) := fun x y e_K ↦
      htnat_gen e_K
        (ULift.ext (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm)
        (ULift.ext (Equiv.symm_apply_apply SSet.opObjEquiv y.down).symm)
    obtain ⟨e_T, he_T⟩ := exists_edge_functionSpace_of_natural b ω hω_trunc t htnat
    refine ⟨homMk e_T, ?_⟩
    rw [htoTgt_edge e_T, he_T]
    have h0 := ht (printedYonedaEvaluationVertex c) c rfl ((eTgt c).symm (𝟙 (HomotopyCategory.mk c)))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.apply_symm_apply, op_id] at h0
    rw [h0]
    exact ConcreteCategory.congr_hom ((closedSievePresheaf J_h).map_id (op (HomotopyCategory.mk c))) T

private theorem homSourceClosedSieve_surj (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (a : SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u})
    (eSrc : ∀ d : C _⦋0⦌,
      π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f })
    (hSrc_nat : ∀ {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
      (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
        (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁)),
      e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge) →
      ∀ x, (eSrc d₁ (spacesπ₀.map (homMk (e.map a)) x)).val = homMk g ≫ (eSrc d₂ x).val)
    (φ : ClosedSieveMatchingFamily (infinityGrothendieckTopologyEquivHomotopy C J) S) :
    let K := SSet.uliftFunctor.{u + 1, u}.obj C.op
    let ω := closedSieveDiagram J
    ∃ e_φ : Edge (X := (ihom K).obj spaces.{u})
        (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K spaces.{u} ω),
      ∀ (d : C _⦋0⦌) (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) (hf : S.arrows f),
        evalClosedSievePt J d
          (spacesπ₀.map (homMk (functionSpaceEdgeValue e_φ (printedYonedaEvaluationVertex d)))
            ((eSrc d).symm ⟨f, hf⟩)) = φ.val f hf := by
  intro K ω
  have hω_trunc : ∀ x, IsTruncatedObject 0 (ω.app (op ⦋0⦌) x) := fun x ↦ by
    rw [closedSieveDiagram_vertex]; exact isTruncatedObject_ofKan_discreteKan _
  have ht_exists : ∀ x : K _⦋0⦌, ∃ t : HomotopyCategory.mk (a.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk (ω.app (op ⦋0⦌) x),
      ∀ (d : C _⦋0⦌) (hx : x = printedYonedaEvaluationVertex d)
        (y : π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj),
        evalClosedSievePt J d (spacesπ₀.map
          (eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (a.app (op ⦋0⦌) v)) hx.symm) ≫
            t ≫ eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx)) y) =
          φ.val (eSrc d y).val (eSrc d y).property := by
    intro x
    obtain ⟨x₀⟩ := x
    let d : C _⦋0⦌ := SSet.opObjEquiv x₀
    have hx₀ : (⟨x₀⟩ : K _⦋0⦌) = printedYonedaEvaluationVertex d := by
      apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x₀).symm
    obtain ⟨t0, ht0⟩ := (bijective_spacesπ₀_map (x := a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))
      (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d))).2
        (fun y ↦ (evalClosedSievePt J d).symm (φ.val (eSrc d y).val (eSrc d y).property))
    refine ⟨eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (a.app (op ⦋0⦌) v)) hx₀) ≫ t0 ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx₀.symm),
      fun d' hx' y ↦ ?_⟩
    have hdd' : d = d' := by
      have := congrArg (fun v : K _⦋0⦌ ↦ SSet.opObjEquiv v.down) (hx₀.symm.trans hx')
      simpa [d, printedYonedaEvaluationVertex] using this
    subst hdd'
    have htr : eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (a.app (op ⦋0⦌) v)) hx'.symm) ≫
        (eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (a.app (op ⦋0⦌) v)) hx₀) ≫ t0 ≫
          eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx₀.symm)) ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (ω.app (op ⦋0⦌) v)) hx') = t0 := by simp
    rw [htr]
    have hty : spacesπ₀.map t0 y =
        (evalClosedSievePt J d).symm (φ.val (eSrc d y).val (eSrc d y).property) :=
      congrFun ht0 y
    rw [hty, Equiv.apply_symm_apply]
  choose t ht using ht_exists
  have htnat_gen : ∀ {x y : K _⦋0⦌} (e_K : K.Edge x y) {d₂ d₁ : C _⦋0⦌}
      (hx : x = printedYonedaEvaluationVertex d₂) (hy : y = printedYonedaEvaluationVertex d₁),
      homMk (e_K.map a) ≫ t y = t x ≫ homMk (e_K.map ω) := by
    rintro _ _ e_K d₂ d₁ rfl rfl
    let g_edge : C.Edge d₁ d₂ := edgeOpFlip (Edge.mk e_K.edge.down (congrArg ULift.down e_K.src_eq)
      (congrArg ULift.down e_K.tgt_eq))
    have he_K : e_K.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g_edge.edge) := by
      apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv e_K.edge.down).symm
    apply (bijective_spacesπ₀_map (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d₁))).1
    funext q
    apply (evalClosedSievePt J d₁).injective
    simp only [Functor.map_comp, types_comp_apply]
    have hL := ht (printedYonedaEvaluationVertex d₁) d₁ rfl (spacesπ₀.map (homMk (e_K.map a)) q)
    have hR := ht (printedYonedaEvaluationVertex d₂) d₂ rfl q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL hR
    rw [hL, evalClosedSievePt_nat J g_edge e_K he_K, hR]
    apply Subtype.ext
    have h1 := hSrc_nat g_edge e_K he_K q
    have h2 := φ.property (homMk g_edge) (eSrc d₂ q).val (eSrc d₂ q).property
    have hφ_eq : ∀ {f₁ f₂ : HomotopyCategory.mk d₁ ⟶ HomotopyCategory.mk c} (hf : f₁ = f₂)
        (h₁ : S.arrows f₁) (h₂ : S.arrows f₂), (φ.val f₁ h₁).val = (φ.val f₂ h₂).val := by
      rintro _ _ rfl _ _; rfl
    exact (hφ_eq h1 _ _).trans h2
  have htnat : ∀ ⦃x y : K _⦋0⦌⦄ (e_K : K.Edge x y),
      homMk (e_K.map a) ≫ t y = t x ≫ homMk (e_K.map ω) := fun x y e_K ↦
    htnat_gen e_K
      (ULift.ext (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm)
      (ULift.ext (Equiv.symm_apply_apply SSet.opObjEquiv y.down).symm)
  obtain ⟨e_φ, he_φ⟩ := exists_edge_functionSpace_of_natural a ω hω_trunc t htnat
  refine ⟨e_φ, fun d f hf ↦ ?_⟩
  rw [he_φ]
  have h0 := ht (printedYonedaEvaluationVertex d) d rfl ((eSrc d).symm ⟨f, hf⟩)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h0
  refine h0.trans ?_
  have hφ_eq : ∀ {f₁ f₂ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c} (h : f₁ = f₂)
      (h₁ : S.arrows f₁) (h₂ : S.arrows f₂), φ.val f₁ h₁ = φ.val f₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  exact hφ_eq (congrArg Subtype.val ((eSrc d).apply_symm_apply ⟨f, hf⟩)) _ _

private theorem homSourceClosedSieve_mkMatching (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (a : SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u})
    (eSrc : ∀ d : C _⦋0⦌,
      π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f })
    (hSrc_nat : ∀ {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
      (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
        (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁)),
      e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge) →
      ∀ x, (eSrc d₁ (spacesπ₀.map (homMk (e.map a)) x)).val = homMk g ≫ (eSrc d₂ x).val)
    (e_g : Edge (X := (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.op)).obj spaces.{u})
      (functionSpaceVertexEquiv (SSet.uliftFunctor.{u + 1, u}.obj C.op) spaces.{u} a)
      (functionSpaceVertexEquiv (SSet.uliftFunctor.{u + 1, u}.obj C.op) spaces.{u}
        (closedSieveDiagram J)))
    {d₁ d₂ : C _⦋0⦌} (k : HomotopyCategory.mk d₁ ⟶ HomotopyCategory.mk d₂)
    (f : HomotopyCategory.mk d₂ ⟶ HomotopyCategory.mk c) (hf : S.arrows f) :
    (evalClosedSievePt J d₁ (spacesπ₀.map
        (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d₁)))
        ((eSrc d₁).symm ⟨k ≫ f, S.downward_closed hf k⟩))).val =
      (evalClosedSievePt J d₂ (spacesπ₀.map
        (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d₂)))
        ((eSrc d₂).symm ⟨f, hf⟩))).val.pullback k := by
  obtain ⟨g_edge, hg_edge⟩ := exists_edge_homMk k
  let e_K := mkOpEdge g_edge
  have hsrc_pt : spacesπ₀.map (homMk (e_K.map a)) ((eSrc d₂).symm ⟨f, hf⟩) =
      (eSrc d₁).symm ⟨k ≫ f, S.downward_closed hf k⟩ := by
    apply (eSrc d₁).injective
    apply Subtype.ext
    rw [hSrc_nat g_edge e_K rfl, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hg_edge]
  have hstep : evalClosedSievePt J d₁ (spacesπ₀.map
        (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d₁)))
        ((eSrc d₁).symm ⟨k ≫ f, S.downward_closed hf k⟩)) =
      (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).map k.op
        (evalClosedSievePt J d₂ (spacesπ₀.map
          (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d₂)))
          ((eSrc d₂).symm ⟨f, hf⟩))) := by
    rw [← hsrc_pt, ← Functor.map_comp_apply,
      functionSpaceEdgeValue_naturality e_g e_K, Functor.map_comp_apply,
      evalClosedSievePt_nat J g_edge e_K rfl, hg_edge]
  exact congrArg Subtype.val hstep

private theorem homSourceClosedSieve_equiv (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c))
    (a : SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u})
    (eSrc : ∀ d : C _⦋0⦌,
      π₀ (spaces.vertexEquiv (a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d))).obj ≃
        { f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c // S.arrows f })
    (hSrc_nat : ∀ {d₁ d₂ : C _⦋0⦌} (g : C.Edge d₁ d₂)
      (e : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Edge
        (printedYonedaEvaluationVertex d₂) (printedYonedaEvaluationVertex d₁)),
      e.edge = ULift.up.{u + 1} (SSet.opObjEquiv.symm g.edge) →
      ∀ x, (eSrc d₁ (spacesπ₀.map (homMk (e.map a)) x)).val = homMk g ≫ (eSrc d₂ x).val) :
    let J_h := infinityGrothendieckTopologyEquivHomotopy C J
    let K := SSet.uliftFunctor.{u + 1, u}.obj C.op
    let ω := closedSieveDiagram J
    ∃ e : (HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} a) ⟶
          HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) ≃
        ClosedSieveMatchingFamily J_h S,
      ∀ (e_g : Edge (X := (ihom K).obj spaces.{u})
          (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K spaces.{u} ω))
        (d : C _⦋0⦌) (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) (hf : S.arrows f),
        (e (homMk e_g)).val f hf =
          evalClosedSievePt J d (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d)))
            ((eSrc d).symm ⟨f, hf⟩)) := by
  intro J_h K ω
  have hω_trunc : ∀ x, IsTruncatedObject 0 (ω.app (op ⦋0⦌) x) := fun x ↦ by
    rw [closedSieveDiagram_vertex]; exact isTruncatedObject_ofKan_discreteKan _
  let toSrcFun (g : HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} a) ⟶
      HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) :
      ClosedSieveMatchingFamily J_h S :=
    let e_g := (exists_edge_homMk g).choose
    ⟨fun d f hf ↦
      evalClosedSievePt J (HomotopyCategory.objEquiv d)
        (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g
            (printedYonedaEvaluationVertex (HomotopyCategory.objEquiv d))))
          ((eSrc (HomotopyCategory.objEquiv d)).symm ⟨f, hf⟩)),
     fun d₁ d₂ k f hf ↦ by
      obtain ⟨d₁, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₁
      obtain ⟨d₂, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₂
      exact homSourceClosedSieve_mkMatching J S a eSrc hSrc_nat e_g k f hf⟩
  have htoSrc_edge : ∀ (e_g : Edge (X := (ihom K).obj spaces.{u})
      (functionSpaceVertexEquiv K spaces.{u} a) (functionSpaceVertexEquiv K spaces.{u} ω))
      (d : C _⦋0⦌) (f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) (hf : S.arrows f),
      (toSrcFun (homMk e_g)).val f hf =
        evalClosedSievePt J d (spacesπ₀.map (homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d)))
          ((eSrc d).symm ⟨f, hf⟩)) := by
    intro e_g d f hf
    dsimp only [toSrcFun]
    have hspec := (exists_edge_homMk (homMk e_g)).choose_spec
    rw [homMk_functionSpaceEdgeValue_eq hspec]
    rfl
  refine ⟨Equiv.ofBijective toSrcFun ⟨?_, ?_⟩, htoSrc_edge⟩
  · intro g₁ g₂ h
    obtain ⟨e₁, rfl⟩ := exists_edge_homMk g₁
    obtain ⟨e₂, rfl⟩ := exists_edge_homMk g₂
    apply homMk_eq_of_functionSpaceEdgeValue hω_trunc
    intro x
    obtain ⟨x₀⟩ := x
    let d : C _⦋0⦌ := SSet.opObjEquiv x₀
    have hx_eq : (⟨x₀⟩ : K _⦋0⦌) = printedYonedaEvaluationVertex d := by
      apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x₀).symm
    rw [hx_eq]
    apply (bijective_spacesπ₀_map (closedSieveDiagram_vertex J (printedYonedaEvaluationVertex d))).1
    funext y
    apply (evalClosedSievePt J d).injective
    have hy : y = (eSrc d).symm (eSrc d y) := ((eSrc d).symm_apply_apply y).symm
    rw [hy, ← htoSrc_edge e₁ d (eSrc d y).val (eSrc d y).property,
      ← htoSrc_edge e₂ d (eSrc d y).val (eSrc d y).property, h]
  · intro φ
    obtain ⟨e_φ, he_φ⟩ := homSourceClosedSieve_surj J S a eSrc hSrc_nat φ
    refine ⟨homMk e_φ, Subtype.ext ?_⟩
    funext d f hf
    induction d using HomotopyCategory.rec with
    | mk d =>
      rw [htoSrc_edge e_φ d f hf, he_φ d f hf]

/-- For any sieve `S` on `c`, precomposition by `monoOfHomotopySieve S` on `Hom_{h(P(C))}(-, Ω_J)`
is conjugate to `closedSieveRestrict J_h S`. -/
theorem bijective_precomp_monoOfHomotopySieve_closedSieve_iff
    (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) :
    Function.Bijective (fun g : HomotopyCategory.mk (edgeTarget (monoOfHomotopySieve S)) ⟶
        HomotopyCategory.mk (closedSieveDiscretePresheaf J) ↦
      homMk (edgeOfMap (monoOfHomotopySieve S)) ≫ g) ↔
    Function.Bijective (closedSieveRestrict (infinityGrothendieckTopologyEquivHomotopy C J) S) := by
  let u : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.op)).obj spaces.{u} :=
    monoOfHomotopySieve S
  let K := SSet.uliftFunctor.{u + 1, u}.obj C.op
  let a : K ⟶ spaces.{u} := (functionSpaceVertexEquiv K spaces.{u}).symm (edgeSource u)
  let b : K ⟶ spaces.{u} := (functionSpaceVertexEquiv K spaces.{u}).symm (edgeTarget u)
  let ω : K ⟶ spaces.{u} := closedSieveDiagram J
  obtain ⟨eSrc, eTgt, hu_compat, h_nat⟩ := monoOfHomotopySieve_piZero_equiv S
  obtain ⟨hHomTgt_base, htoTgt_val⟩ := homTargetClosedSieve_equiv J b eTgt (fun g e he ↦ (h_nat g e he).2)
  obtain ⟨hHomSrc_base, htoSrc_edge⟩ := homSourceClosedSieve_equiv J S a eSrc (fun g e he ↦ (h_nat g e he).1)
  have hb_eq : edgeTarget u = functionSpaceVertexEquiv K spaces.{u} b :=
    ((functionSpaceVertexEquiv K spaces.{u}).apply_symm_apply (edgeTarget u)).symm
  have ha_eq : edgeSource u = functionSpaceVertexEquiv K spaces.{u} a :=
    ((functionSpaceVertexEquiv K spaces.{u}).apply_symm_apply (edgeSource u)).symm
  let hHomTgt_equiv :
      (HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (edgeTarget u) ⟶
        HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) ≃
        (closedSievePresheaf (infinityGrothendieckTopologyEquivHomotopy C J)).obj
          (op (HomotopyCategory.mk c)) :=
    (Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq))
      (Iso.refl _)).trans hHomTgt_base
  let hHomSrc_equiv :
      (HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (edgeSource u) ⟶
        HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω)) ≃
        ClosedSieveMatchingFamily (infinityGrothendieckTopologyEquivHomotopy C J) S :=
    (Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq))
      (Iso.refl _)).trans hHomSrc_base
  have hsq : hHomSrc_equiv ∘ (fun g ↦ homMk (edgeOfMap u) ≫ g) =
      closedSieveRestrict (infinityGrothendieckTopologyEquivHomotopy C J) S ∘ hHomTgt_equiv := by
    funext g
    apply Subtype.ext
    funext d f hf
    obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d
    let g_b : HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} b) ⟶
        HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω) :=
      eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq.symm) ≫ g
    let ug_a : HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} a) ⟶
        HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω) :=
      eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq.symm) ≫
        homMk (edgeOfMap u) ≫ g
    obtain ⟨e_g, he_g⟩ := exists_edge_homMk g_b
    obtain ⟨e_ug, he_ug⟩ := exists_edge_homMk ug_a
    let ev_d : (ihom K).obj spaces.{u} ⟶ spaces.{u} :=
      evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}
    have hsrc_d : (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌) (edgeSource u) =
        a.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) := by
      rw [ha_eq]; exact eval_functionSpaceVertex a (printedYonedaEvaluationVertex d)
    have htgt_d : (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}).app (op ⦋0⦌) (edgeTarget u) =
        b.app (op ⦋0⦌) (printedYonedaEvaluationVertex d) := by
      rw [hb_eq]; exact eval_functionSpaceVertex b (printedYonedaEvaluationVertex d)
    have hcomp_ev : homMk (functionSpaceEdgeValue e_ug (printedYonedaEvaluationVertex d)) =
        homMk (((edgeOfMap u).map ev_d).ofEq hsrc_d htgt_d) ≫
          homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d)) := by
      have hrel : homMk e_ug = eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq.symm) ≫
          homMk (edgeOfMap u) ≫ eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq) ≫
          homMk e_g := by
        rw [he_ug, he_g]; simp [ug_a, g_b]
      have h1 := congrArg (mapHomotopyCategory ev_d).map hrel
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
        eqToHom_map, eqToHom_map,
        SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk] at h1
      have hkey : ∀ {x₁ y₁ x₂ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (e : spaces.{u}.Edge x₁ y₁),
          homMk (e.ofEq hx hy) =
            eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
              eqToHom (congrArg HomotopyCategory.mk hy) := by
        rintro _ _ _ _ rfl rfl e; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      have hL : homMk (functionSpaceEdgeValue e_ug (printedYonedaEvaluationVertex d)) =
          eqToHom (congrArg HomotopyCategory.mk
              (eval_functionSpaceVertex a (printedYonedaEvaluationVertex d)).symm) ≫
            homMk (e_ug.map ev_d) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (eval_functionSpaceVertex ω (printedYonedaEvaluationVertex d))) :=
        hkey (eval_functionSpaceVertex a (printedYonedaEvaluationVertex d))
          (eval_functionSpaceVertex ω (printedYonedaEvaluationVertex d)) (e_ug.map ev_d)
      have hR1 : homMk (((edgeOfMap u).map ev_d).ofEq hsrc_d htgt_d) =
          eqToHom (congrArg HomotopyCategory.mk hsrc_d.symm) ≫
            homMk ((edgeOfMap u).map ev_d) ≫
            eqToHom (congrArg HomotopyCategory.mk htgt_d) :=
        hkey hsrc_d htgt_d ((edgeOfMap u).map ev_d)
      have hR2 : homMk (functionSpaceEdgeValue e_g (printedYonedaEvaluationVertex d)) =
          eqToHom (congrArg HomotopyCategory.mk
              (eval_functionSpaceVertex b (printedYonedaEvaluationVertex d)).symm) ≫
            homMk (e_g.map ev_d) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (eval_functionSpaceVertex ω (printedYonedaEvaluationVertex d))) :=
        hkey (eval_functionSpaceVertex b (printedYonedaEvaluationVertex d))
          (eval_functionSpaceVertex ω (printedYonedaEvaluationVertex d)) (e_g.map ev_d)
      rw [hL, hR1, hR2, h1]
      simp only [Category.assoc, eqToHom_trans_assoc]
    have hLHS : (hHomSrc_equiv (homMk (edgeOfMap u) ≫ g)).val f hf =
        evalClosedSievePt J d (spacesπ₀.map
          (homMk (functionSpaceEdgeValue e_ug (printedYonedaEvaluationVertex d)))
          ((eSrc d).symm ⟨f, hf⟩)) := by
      have harg : (Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq))
          (Iso.refl _)) (homMk (edgeOfMap u) ≫ g) = homMk e_ug := by
        change eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq.symm) ≫
            (homMk (edgeOfMap u) ≫ g) ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact he_ug.symm
      change (hHomSrc_base ((Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) ha_eq))
        (Iso.refl _)) (homMk (edgeOfMap u) ≫ g))).val f hf = _
      rw [harg]
      exact htoSrc_edge e_ug d f hf
    have hRHS : hHomTgt_equiv g = hHomTgt_base (homMk e_g) := by
      have harg : (Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq))
          (Iso.refl _)) g = homMk e_g := by
        change eqToHom (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq.symm) ≫ g ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact he_g.symm
      change hHomTgt_base ((Iso.homCongr (eqToIso (congrArg (HomotopyCategory.mk (X := (ihom K).obj spaces.{u})) hb_eq))
        (Iso.refl _)) g) = _
      rw [harg]
    dsimp only [Function.comp_apply]
    rw [hLHS, hcomp_ev, Functor.map_comp, types_comp_apply]
    have hpush : spacesπ₀.map (homMk (((edgeOfMap u).map ev_d).ofEq hsrc_d htgt_d)) ((eSrc d).symm ⟨f, hf⟩) =
        (eTgt d).symm f := by
      apply (eTgt d).injective
      rw [hu_compat d ((eSrc d).symm ⟨f, hf⟩), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hpush, htoTgt_val e_g d ((eTgt d).symm f), Equiv.apply_symm_apply]
    change (closedSievePresheaf _).map f.op (hHomTgt_base (homMk e_g)) =
      (closedSievePresheaf _).map f.op (hHomTgt_equiv g)
    rw [hRHS]
  change Function.Bijective (fun g : HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (edgeTarget u) ⟶
      HomotopyCategory.mk (X := (ihom K).obj spaces.{u}) (functionSpaceVertexEquiv K spaces.{u} ω) ↦
    homMk (edgeOfMap u) ≫ g) ↔ _
  rw [← Function.Bijective.of_comp_iff' hHomSrc_equiv.bijective, hsq,
    Function.Bijective.of_comp_iff _ hHomTgt_equiv.bijective]

/-- `Ω_J` is a `J`-sheaf in `presheaves C`. -/
theorem isSiteSheaf_closedSieveDiscretePresheaf (J : InfinityGrothendieckTopology C) :
    IsSiteSheaf J (closedSieveDiscretePresheaf J) := by
  rintro u ⟨c, R, hR, rfl⟩
  rw [isEquivalenceEdge_representedEdge_iff_bijective_precomp
    (isTruncatedObject_closedSieveDiscretePresheaf J)]
  change Function.Bijective (fun g : HomotopyCategory.mk (edgeTarget (monoOfHomotopySieve
      ((sieveEquivObjectSieve c).symm R))) ⟶ HomotopyCategory.mk (closedSieveDiscretePresheaf J) ↦
    homMk (edgeOfMap (monoOfHomotopySieve ((sieveEquivObjectSieve c).symm R))) ≫ g)
  rw [bijective_precomp_monoOfHomotopySieve_closedSieve_iff]
  have hR' : (sieveEquivObjectSieve c).symm R ∈
      (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) := by
    change (sieveEquivObjectSieve c) ((sieveEquivObjectSieve c).symm R) ∈ J.sieves c
    simpa using hR
  exact closedSieveRestrict_bijective (infinityGrothendieckTopologyEquivHomotopy C J) hR'

/-- **HTT Lemma 6.2.2.16.** Let `C` be a small ∞-category equipped with a Grothendieck topology
`J`, and let `R : ObjectSieve c` be a sieve on `c ∈ C`. Then the monomorphism
`monoOfSieve R : U_R ↪ j(c)` is a `coveringMonos J`-local equivalence if and only if `R` is a
`J`-covering sieve. -/
theorem mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff
    (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (R : ObjectSieve c) :
    LocalEquivalences.IsLocalEquivalence (coveringMonos J) (monoOfSieve R) ↔
      R ∈ J.sieves c := by
  constructor
  · intro hloc
    by_contra hnot
    have heq := hloc (closedSieveDiscretePresheaf J) (isSiteSheaf_closedSieveDiscretePresheaf J)
    rw [isEquivalenceEdge_representedEdge_iff_bijective_precomp
      (isTruncatedObject_closedSieveDiscretePresheaf J)] at heq
    have hbij : Function.Bijective (closedSieveRestrict
        (infinityGrothendieckTopologyEquivHomotopy C J) ((sieveEquivObjectSieve c).symm R)) :=
      (bijective_precomp_monoOfHomotopySieve_closedSieve_iff J
        ((sieveEquivObjectSieve c).symm R)).1 heq
    have hnot' : (sieveEquivObjectSieve c).symm R ∉
        (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) := by
      intro hmem
      have hmem' : (sieveEquivObjectSieve c) ((sieveEquivObjectSieve c).symm R) ∈ J.sieves c := hmem
      exact hnot (by simpa using hmem')
    exact closedSieveRestrict_not_injective (infinityGrothendieckTopologyEquivHomotopy C J) hnot'
      hbij.1
  · intro hR z hz
    exact hz (monoOfSieve R) ⟨c, R, hR, rfl⟩

/-- **Injectivity in HTT Proposition 6.2.2.17.** Two Grothendieck topologies on `C` with the same
sheaves are equal: by Lemma 6.2.2.16 a sieve `R` covers exactly when `monoOfSieve R` is a local
equivalence, which only depends on the class of sheaves. -/
theorem eq_of_isSiteSheaf_iff {J J' : InfinityGrothendieckTopology C}
    (h : ∀ F, IsSiteSheaf J F ↔ IsSiteSheaf J' F) : J = J' := by
  ext c R
  rw [← mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff J R,
    ← mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff J' R]
  exact ⟨fun hf z hz ↦ hf z ((h z).2 hz), fun hf z hz ↦ hf z ((h z).1 hz)⟩

/-- Recovery of `J` from a class of arrows, under explicit bounds: any topological strongly
saturated class `W` in `presheaves C` sandwiched between `coveringMonos J` and the
`coveringMonos J`-local equivalences recovers `J` via `topologyOfClass`. The unconditional
injectivity statement is `eq_of_isSiteSheaf_iff`. -/
theorem topologyOfClass_eq_of_bounds (J : InfinityGrothendieckTopology C)
    {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C)}
    (hW : IsTopologicalStronglySaturated.{u + 1, u} W)
    (hsub : coveringMonos J ⊆ W)
    (hle : ∀ f ∈ W, LocalEquivalences.IsLocalEquivalence (coveringMonos J) f) :
    topologyOfClass hW = J := by
  ext c R
  rw [mem_topologyOfClass_sieves_iff]
  exact ⟨fun hm ↦ (mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff J R).1 (hle _ hm),
    fun hR ↦ hsub ⟨c, R, hR, rfl⟩⟩

end DiscreteSheaf

end

end HigherToposTheory
