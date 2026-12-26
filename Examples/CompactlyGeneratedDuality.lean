module

public import HigherToposTheory.Chapter5.CompactlyGeneratedDuality
public import HigherToposTheory.Chapter5.IndPosets
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete

/-!
# Concrete positive and separating witnesses for HTT Notation 5.5.7.7 (`κ = ℵ₀`)

At smallness universe `u = 0` and regular cardinal `κ = ℵ₀` (`Cardinal.aleph0`):

1. **Positive non-equivalence witness (`Fin 2 ⇄ Fin 3`)**:
   Both `C2 = nerve (ULift (Fin 2))` and `C3 = nerve (ULift (Fin 3))` are `ℵ₀`-compactly generated
   quasicategories in `SSet.{1}`. The Galois connection `FPos ⊣ GPos` (`FPos` not a categorical
   equivalence) gives an edge of `largePrLKappa ℵ₀` whose right adjoint `GPos` lies in
   `largePrRKappa ℵ₀`, and whose image under `largePrLKappaDuality ℵ₀` represents a functor
   equivalent to `GPos`.
2. **Negative separating witness (`Fin 2 ⇄ WithTop ℕ`)**:
   Via an explicit order isomorphism `KappaIdeal ℕ ℵ₀ ≃o WithTop ℕ`, `CNatTop = nerve (ULift (WithTop ℕ))`
   is `ℵ₀`-compactly generated (`Ind_{ℵ₀}(N(ℕ)) ≃ CNatTop` and `WithTop ℕ` is a complete lattice).
   The Galois connection `FNeg ⊣ GNeg` (`FNeg(0) = 0, FNeg(1) = ⊤`; `GNeg(x) = 1 ↔ x = ⊤`) defines
   an edge `FNeg` of `prL.{0}` and an edge `GNeg` of `prR.{0}`, yet `GNeg` fails `ℵ₀`-continuity on
   `⨆ n : ℕ = ⊤`. Consequently `FNeg ∉ largePrLKappa ℵ₀`, `GNeg ∉ largePrRKappa ℵ₀`, and the
   `prLToPrROp` image of `FNeg` lies in `(prR.{0}).op \ (largePrRKappa ℵ₀).op`, certifying strict
   inclusions `largePrLKappa ℵ₀ < prL` and `largePrRKappa ℵ₀ < prR`.
3. **`Rex(ℵ₀)` intersection separation (`essSmallCatRexKappa ℵ₀ < largeCatRexKappa ℵ₀`)**:
   `C2` is a vertex of `essSmallCatRexKappa ℵ₀ = largeCatRexKappa ℵ₀ ⊓ essSmallCatSubcomplex`,
   whereas `nerve (Set (Type 0))` admits all `ℵ₀`-small colimits (hence is a vertex of
   `largeCatRexKappa ℵ₀`) yet is not essentially `0`-small, certifying the strict inclusion
   `essSmallCatRexKappa.{0} ℵ₀ < largeCatRexKappa.{0} ℵ₀`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactlyGeneratedDuality

public noncomputable section

abbrev P2 : Type 1 := ULift.{1, 0} (Fin 2)
abbrev P3 : Type 1 := ULift.{1, 0} (Fin 3)
abbrev PNatTop : Type 1 := ULift.{1, 0} (WithTop ℕ)
abbrev PNat : Type 1 := ULift.{1, 0} ℕ

abbrev C2 : SSet.{1} := nerve P2
abbrev C3 : SSet.{1} := nerve P3
abbrev CNatTop : SSet.{1} := nerve PNatTop
abbrev KNat : SSet.{1} := nerve PNat

abbrev C2Q : SmallQuasicategory.{1} := ⟨C2, inferInstance⟩
abbrev C3Q : SmallQuasicategory.{1} := ⟨C3, inferInstance⟩
abbrev CNatTopQ : SmallQuasicategory.{1} := ⟨CNatTop, inferInstance⟩

private theorem subcomplex_range_le_of_yonedaEquiv_mem_local {X : SSet.{2}} {A : X.Subcomplex}
    {n : ℕ} {e : (Δ[n] : SSet.{2}) ⟶ X} (he : SSet.yonedaEquiv e ∈ A.obj (op ⦋n⦌)) :
    Subcomplex.range e ≤ A := by
  rintro ⟨m⟩ _ ⟨z, rfl⟩
  have hz : e.app (op m) z = X.map (stdSimplex.objEquiv z).op (SSet.yonedaEquiv e) := by
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
      Equiv.symm_apply_apply]
  rw [hz]
  exact A.map _ he

/-! ### Part 1: Compact generation of `C2`, `C3`, and `CNatTop` -/

private theorem exists_isLUB_fin2 (s : Set (Fin 2)) : ∃ a : Fin 2, IsLUB s a := by
  by_cases h1 : (1 : Fin 2) ∈ s
  · refine ⟨1, fun x _ ↦ by fin_cases x <;> decide, fun b hb ↦ hb h1⟩
  · refine ⟨0, fun x hx ↦ ?_, fun b _ ↦ by fin_cases b <;> decide⟩
    fin_cases x
    · decide
    · exact False.elim (h1 hx)

private theorem exists_isLUB_fin3 (s : Set (Fin 3)) : ∃ a : Fin 3, IsLUB s a := by
  by_cases h2 : (2 : Fin 3) ∈ s
  · refine ⟨2, fun x _ ↦ by fin_cases x <;> decide, fun b hb ↦ hb h2⟩
  · by_cases h1 : (1 : Fin 3) ∈ s
    · refine ⟨1, fun x hx ↦ ?_, fun b hb ↦ hb h1⟩
      fin_cases x
      · decide
      · decide
      · exact False.elim (h2 hx)
    · refine ⟨0, fun x hx ↦ ?_, fun b _ ↦ by fin_cases b <;> decide⟩
      fin_cases x
      · decide
      · exact False.elim (h1 hx)
      · exact False.elim (h2 hx)

theorem isPresentable_C2 : IsPresentableQuasicategory.{0, 1} C2 :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Fin 2)).2 exists_isLUB_fin2

theorem isPresentable_C3 : IsPresentableQuasicategory.{0, 1} C3 :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := Fin 3)).2 exists_isLUB_fin3

theorem isPresentable_CNatTop : IsPresentableQuasicategory.{0, 1} CNatTop :=
  (isPresentableQuasicategory_nerve_ulift_iff_isLUB (A := WithTop ℕ)).2
    fun s ↦ ⟨sSup s, isLUB_sSup s⟩

theorem isKappaAccessible_C2 : IsKappaAccessibleQuasicategory.{1, 0, 0} C2 Cardinal.aleph0 :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0
    (by simp [HasCardinalLT] : HasCardinalLT (Fin 2) Cardinal.aleph0.{0})
    (categoricalEquivalences.of_isIso (𝟙 C2))

theorem isKappaAccessible_C3 : IsKappaAccessibleQuasicategory.{1, 0, 0} C3 Cardinal.aleph0 :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0
    (by simp [HasCardinalLT] : HasCardinalLT (Fin 3) Cardinal.aleph0.{0})
    (categoricalEquivalences.of_isIso (𝟙 C3))

theorem isCompactlyGenerated_C2 : IsCompactlyGeneratedQuasicategory.{0, 1} C2 :=
  ⟨isPresentable_C2, isKappaAccessible_C2⟩

theorem isCompactlyGenerated_C3 : IsCompactlyGeneratedQuasicategory.{0, 1} C3 :=
  ⟨isPresentable_C3, isKappaAccessible_C3⟩

private def toKappaIdealNat (x : WithTop ℕ) : KappaIdeal ℕ Cardinal.aleph0.{0} :=
  ⟨⟨Set.ofPred (fun n : ℕ ↦ (n : WithTop ℕ) ≤ x),
      fun _ _ hab hbx ↦ le_trans (WithTop.coe_le_coe.2 hab) hbx⟩,
    fun S hS hCard ↦ by
      have hFin : S.Finite := by
        simp only [HasCardinalLT, Cardinal.lift_id'] at hCard
        exact Cardinal.lt_aleph0_iff_set_finite.1 hCard
      revert hS
      refine Set.Finite.induction_on S hFin ?_ ?_
      · intro _
        refine ⟨0, ?_, fun _ h ↦ False.elim h⟩
        change ((0 : ℕ) : WithTop ℕ) ≤ x
        cases x <;> simp
      · intro a s _ _ ih hSub
        have hax : (a : WithTop ℕ) ≤ x := hSub (Set.mem_insert a s)
        obtain ⟨b, hbx, hbs⟩ := ih (Set.Subset.trans (Set.subset_insert a s) hSub)
        rcases le_total a b with hab | hba
        · refine ⟨b, hbx, fun y hy ↦ ?_⟩
          rcases Set.mem_insert_iff.1 hy with rfl | hys
          · exact hab
          · exact hbs y hys
        · refine ⟨a, hax, fun y hy ↦ ?_⟩
          rcases Set.mem_insert_iff.1 hy with rfl | hys
          · exact le_rfl
          · exact le_trans (hbs y hys) hba⟩

private theorem mem_toKappaIdealNat (x : WithTop ℕ) (n : ℕ) :
    n ∈ toKappaIdealNat x ↔ (n : WithTop ℕ) ≤ x := Iff.rfl

private def ofKappaIdealNat (I : KappaIdeal ℕ Cardinal.aleph0.{0}) : WithTop ℕ :=
  sSup ((fun n : ℕ ↦ (n : WithTop ℕ)) '' (I : Set ℕ))

private theorem zero_mem_kappaIdealNat (I : KappaIdeal ℕ Cardinal.aleph0.{0}) : (0 : ℕ) ∈ I := by
  have hEmpty : HasCardinalLT (∅ : Set ℕ) Cardinal.aleph0.{0} := by
    simp [HasCardinalLT, Cardinal.aleph0_pos]
  obtain ⟨b, hb, -⟩ := I.2 ∅ (Set.empty_subset _) hEmpty
  exact I.1.lower (Nat.zero_le b) hb

private theorem mem_kappaIdealNat_iff_le_ofKappaIdealNat
    (I : KappaIdeal ℕ Cardinal.aleph0.{0}) (n : ℕ) :
    (n : WithTop ℕ) ≤ ofKappaIdealNat I ↔ n ∈ I := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ le_sSup ⟨n, hn, rfl⟩⟩
  by_contra hn
  cases n with
  | zero => exact hn (zero_mem_kappaIdealNat I)
  | succ m =>
    have hBound : ofKappaIdealNat I ≤ (m : WithTop ℕ) := by
      refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      apply WithTop.coe_le_coe.2
      by_contra hkm
      have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hkm)
      exact hn (I.1.lower hmk hk)
    exact Nat.not_succ_le_self m (WithTop.coe_le_coe.1 (le_trans hle hBound))

/-- The `ℵ₀`-ideals of `ℕ` are order-isomorphic to `WithTop ℕ`. -/
def kappaIdealNatOrderIso : KappaIdeal ℕ Cardinal.aleph0.{0} ≃o WithTop ℕ where
  toFun := ofKappaIdealNat
  invFun := toKappaIdealNat
  left_inv I := by
    apply SetLike.ext
    intro n
    rw [mem_toKappaIdealNat]
    exact mem_kappaIdealNat_iff_le_ofKappaIdealNat I n
  right_inv x := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hk
    · cases x with
      | top =>
        cases hSup : ofKappaIdealNat (toKappaIdealNat ⊤) with
        | top => exact le_rfl
        | coe m =>
          have h1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ ofKappaIdealNat (toKappaIdealNat ⊤) :=
            le_sSup ⟨m + 1, (mem_toKappaIdealNat ⊤ (m + 1)).2 le_top, rfl⟩
          rw [hSup] at h1
          exact False.elim (Nat.not_succ_le_self m (WithTop.coe_le_coe.1 h1))
      | coe m => exact le_sSup ⟨m, (mem_toKappaIdealNat (m : WithTop ℕ) m).2 le_rfl, rfl⟩
  map_rel_iff' {I J} := by
    refine ⟨fun hle n hn ↦ ?_, fun hIJ ↦ sSup_le ?_⟩
    · exact (mem_kappaIdealNat_iff_le_ofKappaIdealNat J n).1
        (le_trans ((mem_kappaIdealNat_iff_le_ofKappaIdealNat I n).2 hn) hle)
    · rintro _ ⟨k, hk, rfl⟩
      exact le_sSup ⟨k, hIJ hk, rfl⟩

private def nerveIsoOfOrderIsoLocal {A B : Type 1} [PartialOrder A] [PartialOrder B] (E : A ≃o B) :
    nerve A ≅ nerve B where
  hom := nerveMap E.monotone.functor
  inv := nerveMap E.symm.monotone.functor
  hom_inv_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (E.symm_apply_apply (nerveEquiv x))
  inv_hom_id := nerve_poset_hom_ext fun x ↦
    nerveEquiv.injective (E.apply_symm_apply (nerveEquiv x))

theorem isKappaAccessible_CNatTop :
    IsKappaAccessibleQuasicategory.{1, 0, 0} CNatTop Cardinal.aleph0 := by
  let : (indObjects (nerve ℕ) Cardinal.aleph0.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hInd : IsKappaAccessibleQuasicategory.{1, 0, 0}
      (indObjects (nerve ℕ) Cardinal.aleph0.{0} : SSet.{1}) Cardinal.aleph0 :=
    isKappaAccessibleQuasicategory_indObjects (nerve ℕ) Cardinal.isRegular_aleph0
  obtain ⟨e, he⟩ := exists_categoricalEquivalences_indObjects_nerve_kappaIdeal ℕ
    Cardinal.isRegular_aleph0
  let iso : nerve (ULift.{1, 0} (KappaIdeal ℕ Cardinal.aleph0.{0})) ≅ CNatTop :=
    nerveIsoOfOrderIsoLocal (ULift.orderIso.trans (kappaIdealNatOrderIso.trans ULift.orderIso.symm))
  exact isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso iso.hom)) hInd

/-- `nerve (ULift (WithTop ℕ))` is `ℵ₀`-compactly generated (`0`-presentable and `ℵ₀`-accessible). -/
theorem isCompactlyGenerated_CNatTop : IsCompactlyGeneratedQuasicategory.{0, 1} CNatTop :=
  ⟨isPresentable_CNatTop, isKappaAccessible_CNatTop⟩

/-! ### Part 2: Positive non-equivalence witness (`Fin 2 ⇄ Fin 3`) -/

def fPosMap (x : P2) : P3 := ⟨⟨x.down.val, by omega⟩⟩

def gPosMap (y : P3) : P2 := ⟨if y.down = 0 then 0 else 1⟩

theorem galois_pos : GaloisConnection fPosMap gPosMap := by
  rintro ⟨a⟩ ⟨b⟩
  fin_cases a <;> fin_cases b <;> decide

abbrev FPos : C2 ⟶ C3 := nerveMap galois_pos.monotone_l.functor
abbrev GPos : C3 ⟶ C2 := nerveMap galois_pos.monotone_u.functor

theorem adj_pos : IsQuasicategoryLeftAdjoint FPos GPos :=
  isQuasicategoryLeftAdjoint_nerveMap galois_pos.adjunction

theorem not_categoricalEquivalences_FPos : ¬ SSet.categoricalEquivalences FPos := by
  intro hCat
  have hEquiv := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences FPos
    hCat).isEquivalence_mapHomotopyCategory
  let y2 : C3 _⦋0⦌ := ComposableArrows.mk₀ (⟨2⟩ : P3)
  obtain ⟨X₀, ⟨i⟩⟩ := hEquiv.essSurj.mem_essImage (HomotopyCategory.mk y2)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X₀
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom i.inv
  have hle : (⟨2⟩ : P3) ≤ nerveEquiv (FPos.app (op ⦋0⦌) x) :=
    leOfHom (CategoryTheory.nerve.homEquiv e)
  have hlt : ((nerveEquiv (FPos.app (op ⦋0⦌) x)).down : Fin 3).val < 2 := by
    change (fPosMap (nerveEquiv x)).down.val < 2
    exact (nerveEquiv x).down.isLt
  exact Nat.not_le_of_lt hlt hle

private theorem allCompact_C3 (y : C3 _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 y := by
  have hFin : HasCardinalLT P3 Cardinal.aleph0.{0} := by simp [HasCardinalLT]
  exact isKappaCompactObject_of_smallPoset hFin
    (hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hFin)
    (categoricalEquivalences.of_isIso (𝟙 C3)) y

theorem preservesSmallColimits_FPos : PresheafAmbient.PreservesSmallColimits.{0} FPos :=
  preservesSmallColimits_of_isQuasicategoryLeftAdjoint adj_pos

/-- Positive edge witness: `FPos` defines an edge of `largePrLKappa.{0} ℵ₀`. -/
theorem mem_largePrLKappa_FPos :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C2Q C3Q).symm FPos).val ∈
      (largePrLKappa.{0} Cardinal.aleph0).obj (op ⦋1⦌) :=
  (mem_prLKappa_edgeEquiv_symm_iff.{0, 1} (C := C2Q) (D := C3Q) Cardinal.aleph0 FPos).2
    ⟨isCompactlyGenerated_C2, isCompactlyGenerated_C3, preservesSmallColimits_FPos,
      fun _ _ ↦ allCompact_C3 _⟩

/-- Positive adjoint witness: `GPos` defines an edge of `largePrRKappa.{0} ℵ₀`. -/
theorem mem_largePrRKappa_GPos :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C3Q C2Q).symm GPos).val ∈
      (largePrRKappa.{0} Cardinal.aleph0).obj (op ⦋1⦌) :=
  (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{0, 1}
    (C := C2Q) (D := C3Q) adj_pos Cardinal.aleph0).1
    mem_largePrLKappa_FPos

/-- Lifted edge `Δ[1] ⟶ largePrLKappa.{0} ℵ₀` representing `FPos`. -/
def posEdgePrLKappa :
    (Δ[1] : SSet.{2}) ⟶ (largePrLKappa.{0} Cardinal.aleph0 : SSet.{2}) :=
  Subcomplex.lift ((catInfinity.edgeEquiv C2Q C3Q).symm FPos).val
    (subcomplex_range_le_of_yonedaEquiv_mem_local mem_largePrLKappa_FPos)

/-- Under the restricted duality `largePrLKappaDuality ℵ₀`, `posEdgePrLKappa` maps to an opposite
edge of `largePrRKappa ℵ₀` representing a functor equivalent to `GPos`. -/
theorem largePrLKappaDuality_posEdge_equivalent_GPos
    {D' C' : SmallQuasicategory.{1}} {G' : D'.1 ⟶ C'.1}
    (hG' : (((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (posEdgePrLKappa ≫ largePrLKappaDuality.{0} Cardinal.aleph0)) ≫
      (opFunctorCompOpFunctorIso.app
        (largePrRKappa.{0} Cardinal.aleph0 : SSet.{2})).hom) ≫
        (largePrRKappa.{0} Cardinal.aleph0).ι = catInfinityEdgeOf G') :
    AreEquivalentFunctors G' GPos := by
  let jL := Subcomplex.homOfLE (largePrLKappa_le_prL.{0} Cardinal.aleph0)
  let jR := Subcomplex.homOfLE (largePrRKappa_le_prR.{0} Cardinal.aleph0)
  have hFL : (posEdgePrLKappa ≫ jL) ≫ prL.{0}.ι =
      catInfinityEdgeOf (C := C2Q) (D := C3Q) FPos := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, posEdgePrLKappa, Subcomplex.lift_ι]
  have hG'R : (((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map ((posEdgePrLKappa ≫ jL) ≫ prLToPrROp.{0})) ≫
      (opFunctorCompOpFunctorIso.app (prR.{0} : SSet.{2})).hom) ≫ prR.{0}.ι =
      catInfinityEdgeOf G' := by
    have hIncl : (posEdgePrLKappa ≫ jL) ≫ prLToPrROp.{0} =
        (posEdgePrLKappa ≫ largePrLKappaDuality.{0} Cardinal.aleph0) ≫ opFunctor.map jR := by
      rw [Category.assoc, ← largePrLKappaDuality_comp_inclusion.{0} Cardinal.aleph0, Category.assoc]
    rw [hIncl]
    have hNat : opFunctor.map
          ((posEdgePrLKappa ≫ largePrLKappaDuality.{0} Cardinal.aleph0) ≫ opFunctor.map jR) ≫
        (opFunctorCompOpFunctorIso.app (prR.{0} : SSet.{2})).hom =
        (opFunctor.map (posEdgePrLKappa ≫ largePrLKappaDuality.{0} Cardinal.aleph0) ≫
          (opFunctorCompOpFunctorIso.app
            (largePrRKappa.{0} Cardinal.aleph0 : SSet.{2})).hom) ≫ jR := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [Category.assoc (stdSimplex.opIso ⦋1⦌).inv, hNat, ← Category.assoc (stdSimplex.opIso ⦋1⦌).inv,
      Category.assoc _ jR, Subcomplex.homOfLE_ι, ← Category.assoc (stdSimplex.opIso ⦋1⦌).inv, hG']
  exact prLToPrROp_edge_rightAdjoint_equivalent.{0}
    (posEdgePrLKappa ≫ jL) (C := C2Q) (D := C3Q) hFL adj_pos hG'R

/-! ### Part 3: Negative separating witness (`Fin 2 ⇄ WithTop ℕ`) -/

def fNegMap (x : P2) : PNatTop :=
  ⟨if x.down = 0 then ((0 : ℕ) : WithTop ℕ) else ⊤⟩

def gNegMap (y : PNatTop) : P2 :=
  ⟨if y.down = ⊤ then 1 else 0⟩

theorem galois_neg : GaloisConnection fNegMap gNegMap := by
  rintro ⟨a⟩ ⟨x⟩
  fin_cases a
  · cases x with
    | top => simp [fNegMap, gNegMap]
    | coe n =>
      change ((0 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
        (0 : Fin 2) ≤ (if (n : WithTop ℕ) = ⊤ then 1 else 0)
      simp
  · cases x with
    | top => simp [fNegMap, gNegMap]
    | coe n =>
      change (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
        (1 : Fin 2) ≤ (if (n : WithTop ℕ) = ⊤ then 1 else 0)
      simp

abbrev FNeg : C2 ⟶ CNatTop := nerveMap galois_neg.monotone_l.functor
abbrev GNeg : CNatTop ⟶ C2 := nerveMap galois_neg.monotone_u.functor

theorem adj_neg : IsQuasicategoryLeftAdjoint FNeg GNeg :=
  isQuasicategoryLeftAdjoint_nerveMap galois_neg.adjunction

private theorem isKappaFiltered_KNat :
    IsKappaFiltered KNat Cardinal.aleph0.{0} := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
  have hFin : S.Finite := by
    simp only [HasCardinalLT, Cardinal.lift_aleph0, Cardinal.lift_id'] at hS
    exact Cardinal.lt_aleph0_iff_set_finite.1 hS
  obtain ⟨m, hm⟩ := hFin.bddAbove (α := PNat)
  exact ⟨m, fun a ha ↦ hm ha⟩

theorem not_isSmallKappaContinuous_GNeg :
    ¬ IsSmallKappaContinuous.{1, 0, 0} GNeg Cardinal.aleph0 := by
  intro hCont
  let inc : PNat ⥤ PNatTop :=
    Monotone.functor (f := fun n : PNat ↦ (⟨(n.down : WithTop ℕ)⟩ : PNatTop)) fun _ _ h ↦
      WithTop.coe_le_coe.2 h
  let d : KNat ⟶ CNatTop := nerveMap inc
  let q : (Δ[0] : SSet.{1}) ⟶ CNatTop := SSet.const (ComposableArrows.mk₀ (⟨⊤⟩ : PNatTop))
  let c : simplicialJoin KNat (Δ[0] : SSet.{1}) ⟶ CNatTop :=
    (nervePosetJoinHomEquiv KNat Δ[0] PNatTop).symm
      ⟨(d, q), fun k _ ↦ by
        change ((posetNerveEval d k).down : WithTop ℕ) ≤ ⊤
        exact le_top⟩
  have hcL : simplicialJoinInl KNat (Δ[0] : SSet.{1}) ≫ c = d :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcR : simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c = q :=
    nervePosetJoinHomEquiv_symm_inr _
  have hcCol : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff, hcL]
    have hApex : rightConeApex c = (⟨⊤⟩ : PNatTop) := by
      dsimp only [rightConeApex]
      change nerveEquiv ((simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = ⟨⊤⟩
      rw [hcR]; rfl
    rw [hApex]
    refine ⟨fun y hy ↦ by obtain ⟨k, rfl⟩ := hy; exact le_top, fun u hu ↦ ?_⟩
    cases h : u.down with
    | top =>
      change (⊤ : WithTop ℕ) ≤ u.down
      rw [h]
    | coe m =>
      have hle := hu ⟨ComposableArrows.mk₀ (ULift.up (m + 1)), rfl⟩
      change WithTop.some (m + 1) ≤ u.down at hle
      rw [h] at hle
      exact absurd (WithTop.coe_le_coe.1 hle) (Nat.not_succ_le_self m)
  let : FunctorToTypes.Small.{0} KNat := small_nerve_liftedPoset ℕ
  have hImageCol : IsColimitDiagram (c ≫ GNeg) :=
    hCont.preserves_colimit isKappaFiltered_KNat c hcCol
  have hImageLUB := (isColimitDiagram_nerve_iff (c ≫ GNeg)).1 hImageCol
  have hApexG : rightConeApex (c ≫ GNeg) = (⟨1⟩ : P2) := by
    dsimp only [rightConeApex]
    change nerveEquiv (((simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c) ≫ GNeg).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = ⟨1⟩
    rw [hcR]; rfl
  rw [hApexG] at hImageLUB
  have hBound : (⟨1⟩ : P2) ≤ (⟨0⟩ : P2) := hImageLUB.2 fun y hy ↦ by
    obtain ⟨k, rfl⟩ := hy
    change gNegMap (posetNerveEval (simplicialJoinInl KNat (Δ[0] : SSet.{1}) ≫ c) k) ≤ ⟨0⟩
    rw [hcL]
    change (if ((k.obj 0).down : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) ≤ 0
    simp
  exact absurd hBound (by decide)

/-- `FNeg` defines a genuine edge of `prL.{0}` between `ℵ₀`-compactly generated `∞`-categories. -/
theorem mem_prL_FNeg :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C2Q CNatTopQ).symm FNeg).val ∈
      prL.{0}.obj (op ⦋1⦌) :=
  (mem_prLAt_edgeEquiv_symm_iff.{0, 1} (C := C2Q) (D := CNatTopQ) FNeg).2
    ⟨isPresentable_C2, isPresentable_CNatTop,
      preservesSmallColimits_of_isQuasicategoryLeftAdjoint adj_neg⟩

/-- `GNeg` defines a genuine edge of `prR.{0}` between `ℵ₀`-compactly generated `∞`-categories. -/
theorem mem_prR_GNeg :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv CNatTopQ C2Q).symm GNeg).val ∈
      prR.{0}.obj (op ⦋1⦌) := by
  have hAccLim :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{0, 1}
      GNeg isPresentable_CNatTop isPresentable_C2).1 ⟨FNeg, adj_neg⟩
  exact (mem_prRAt_edgeEquiv_symm_iff.{0, 1} (C := CNatTopQ) (D := C2Q) GNeg).2
    ⟨isPresentable_CNatTop, isPresentable_C2, hAccLim.1, hAccLim.2⟩

/-- Separating negative witness on `Pr^R`: `GNeg` does NOT lie in `largePrRKappa.{0} ℵ₀`. -/
theorem not_mem_largePrRKappa_GNeg :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv CNatTopQ C2Q).symm GNeg).val ∉
      (largePrRKappa.{0} Cardinal.aleph0).obj (op ⦋1⦌) := fun h ↦
  not_isSmallKappaContinuous_GNeg
    ((mem_prRKappa_edgeEquiv_symm_iff.{0, 1} (C := CNatTopQ) (D := C2Q)
      Cardinal.aleph0 GNeg).1 h).2.2.1

/-- Separating negative witness on `Pr^L`: `FNeg` does NOT lie in `largePrLKappa.{0} ℵ₀`. -/
theorem not_mem_largePrLKappa_FNeg :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C2Q CNatTopQ).symm FNeg).val ∉
      (largePrLKappa.{0} Cardinal.aleph0).obj (op ⦋1⦌) := fun h ↦
  not_mem_largePrRKappa_GNeg
    ((IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{0, 1}
      (C := C2Q) (D := CNatTopQ) adj_neg Cardinal.aleph0).1 h)

/-- Lifted edge `Δ[1] ⟶ prL.{0}` representing `FNeg`. -/
def negEdgePrL : (Δ[1] : SSet.{2}) ⟶ (prL.{0} : SSet.{2}) :=
  Subcomplex.lift ((catInfinity.edgeEquiv C2Q CNatTopQ).symm FNeg).val
    (subcomplex_range_le_of_yonedaEquiv_mem_local mem_prL_FNeg)

/-- Under `prLToPrROp.{0}`, `negEdgePrL` maps to an opposite edge of `prR.{0}` that does NOT lie in
`largePrRKappa.{0} ℵ₀`. -/
theorem not_mem_largePrRKappa_prLToPrROp_negEdge :
    SSet.yonedaEquiv
      ((((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (negEdgePrL ≫ prLToPrROp.{0})) ≫
        (opFunctorCompOpFunctorIso.app (prR.{0} : SSet.{2})).hom) ≫ prR.{0}.ι) ∉
      (largePrRKappa.{0} Cardinal.aleph0).obj (op ⦋1⦌) := by
  rw [← mem_largePrLKappa_one_iff_prLToPrROp.{0} Cardinal.aleph0 negEdgePrL,
    negEdgePrL, Subcomplex.lift_ι]
  exact not_mem_largePrLKappa_FNeg

/-- Strict subcategory inclusion `largePrLKappa.{0} ℵ₀ < prL.{0}`. -/
theorem largePrLKappa_lt_prL : largePrLKappa.{0} Cardinal.aleph0 < prL.{0} :=
  lt_of_le_of_ne (largePrLKappa_le_prL.{0} Cardinal.aleph0) fun hEq ↦
    not_mem_largePrLKappa_FNeg (hEq ▸ mem_prL_FNeg)

/-- Strict subcategory inclusion `largePrRKappa.{0} ℵ₀ < prR.{0}`. -/
theorem largePrRKappa_lt_prR : largePrRKappa.{0} Cardinal.aleph0 < prR.{0} :=
  lt_of_le_of_ne (largePrRKappa_le_prR.{0} Cardinal.aleph0) fun hEq ↦
    not_mem_largePrRKappa_GNeg (hEq ▸ mem_prR_GNeg)

/-! ### Part 4: `Rex(ℵ₀)` intersection witness (`essSmallCatRexKappa ℵ₀ < largeCatRexKappa ℵ₀`) -/

private theorem hasKappaSmallColimits_of_exists_isLUB {A : Type 1} [PartialOrder A]
    (hA : ∀ s : Set A, ∃ a : A, IsLUB s a) (κ : Cardinal.{0}) :
    HasKappaSmallColimits (nerve A) κ := by
  intro K _ d
  obtain ⟨q, hq_base, hq_colim⟩ :=
    (exists_isColimitDiagram_nerve_iff_isLUB d).2 (hA _)
  let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq_base⟩
  have hVal : (simplicialUndercategoryVertexEquiv d c₀).val = q :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply ⟨q, hq_base⟩)
  exact ⟨(simplicialUndercategoryIsoShared d).hom.app (op ⦋0⦌) c₀,
    (isInfinityColimit_iff_isColimitCocone d c₀).1
      ((isInfinityColimit_iff_isColimitDiagram d c₀).2 (hVal.symm ▸ hq_colim))⟩

private theorem preservesKappaSmallColimits_id_local (C : SSet.{1}) (κ : Cardinal.{0}) :
    PreservesKappaSmallColimits (𝟙 C) κ := by
  intro K _ p c hc
  have hEq : ∀ {p' : K ⟶ C} (_ : p = p') (w : Under.mk p ⟶ Under.mk p'),
      w.right = 𝟙 C →
      IsColimitCocone p' (((joinExtensionsArrow K).map w).left.app (op ⦋0⦌) c) := by
    rintro _ rfl w hw
    have hwId : w = 𝟙 (Under.mk p) := Under.UnderMorphism.ext hw
    rw [hwId, CategoryTheory.Functor.map_id]
    exact hc
  exact hEq (Category.comp_id p).symm (joinExtensionsPostcompUnder p (𝟙 C)) rfl

/-- `C2` is a vertex of the replete intersection
`essSmallCatRexKappa.{0} ℵ₀ = largeCatRexKappa.{0} ℵ₀ ⊓ essSmallCatSubcomplex.{0}`. -/
theorem mem_essSmallCatRexKappa_C2 :
    catInfinity.vertexEquiv.symm C2Q ∈
      (essSmallCatRexKappa.{0} Cardinal.aleph0).obj (op ⦋0⦌) := by
  have hid : ∀ C : SmallQuasicategory.{1},
      HasKappaSmallColimits C.1 Cardinal.aleph0.{0} ∧ IsEssentiallySmallQuasicategory.{0} C.1 →
        PreservesKappaSmallColimits (𝟙 C.1) Cardinal.aleph0.{0} := fun C _ ↦
    preservesKappaSmallColimits_id_local C.1 Cardinal.aleph0.{0}
  have hP : HasKappaSmallColimits C2Q.1 Cardinal.aleph0.{0} ∧
      IsEssentiallySmallQuasicategory.{0} C2Q.1 := by
    refine ⟨hasKappaSmallColimits_of_exists_isLUB
      (fun s ↦ by
        obtain ⟨a, ha⟩ := exists_isLUB_fin2 (ULift.down '' s)
        exact ⟨⟨a⟩, fun t ht ↦ ha.1 ⟨t, ht, rfl⟩,
          fun b hb ↦ ha.2 fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hb ht⟩)
      Cardinal.aleph0.{0}, ?_⟩
    exact ⟨C2, small_nerve_liftedPoset (Fin 2), inferInstance, 𝟙 C2,
      categoricalEquivalences.id_mem C2⟩
  have hV : catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm C2Q) = C2Q :=
    catInfinity.vertexEquiv.apply_symm_apply C2Q
  refine (mem_catInfinitySubcategory_zero_iff hid (catInfinity.vertexEquiv.symm C2Q)).2 ?_
  rwa [hV]

abbrev LargePowerPoset : SSet.{1} := nerve (Set (Type 0))
abbrev LargePowerPosetQ : SmallQuasicategory.{1} := ⟨LargePowerPoset, inferInstance⟩

/-- `nerve (Set (Type 0))` lies in `largeCatRexKappa.{0} ℵ₀`. -/
theorem mem_largeCatRexKappa_largePowerPoset :
    catInfinity.vertexEquiv.symm LargePowerPosetQ ∈
      (largeCatRexKappa.{0} Cardinal.aleph0).obj (op ⦋0⦌) := by
  have hid : ∀ C : SmallQuasicategory.{1},
      HasKappaSmallColimits C.1 Cardinal.aleph0.{0} →
        PreservesKappaSmallColimits (𝟙 C.1) Cardinal.aleph0.{0} := fun C _ ↦
    preservesKappaSmallColimits_id_local C.1 Cardinal.aleph0.{0}
  refine (mem_catInfinitySubcategory_zero_iff hid
    (catInfinity.vertexEquiv.symm LargePowerPosetQ)).2 ?_
  have hV : catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm LargePowerPosetQ) =
      LargePowerPosetQ :=
    catInfinity.vertexEquiv.apply_symm_apply LargePowerPosetQ
  exact hV.symm ▸ hasKappaSmallColimits_of_exists_isLUB
    (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) Cardinal.aleph0.{0}

/-- `nerve (Set (Type 0))` is NOT essentially `0`-small. -/
theorem not_isEssentiallySmall_largePowerPoset :
    ¬ IsEssentiallySmallQuasicategory.{0} LargePowerPoset := by
  intro hEss
  obtain ⟨C₀, e, he⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift LargePowerPoset).1 hEss
  have hEqv := he.isEquivalence_mapHomotopyCategory
  have hSurj : ∀ α : Type 0, ∃ x : C₀.1 _⦋0⦌,
      Nonempty ((SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk (ULift.up x)) ≅
        HomotopyCategory.mk (ComposableArrows.mk₀ ({α} : Set (Type 0)))) := by
    intro α
    obtain ⟨X₀, ⟨i⟩⟩ := hEqv.essSurj.mem_essImage
      (HomotopyCategory.mk (ComposableArrows.mk₀ ({α} : Set (Type 0))))
    obtain ⟨u, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X₀
    exact ⟨u.down, ⟨i⟩⟩
  choose φ hφ using hSurj
  have hInj : Function.Injective φ := by
    intro α β hαβ
    obtain ⟨iα⟩ := hφ α
    obtain ⟨iβ⟩ := hφ β
    have hIso : Nonempty
        (HomotopyCategory.mk (ComposableArrows.mk₀ ({α} : Set (Type 0))) ≅
          HomotopyCategory.mk (ComposableArrows.mk₀ ({β} : Set (Type 0)))) :=
      ⟨iα.symm ≪≫ eqToIso (congrArg (fun x ↦
        (SSet.mapHomotopyCategory e).obj (HomotopyCategory.mk (ULift.up x))) hαβ) ≪≫ iβ⟩
    obtain ⟨j⟩ := hIso
    have h1 : ({α} : Set (Type 0)) ≤ {β} :=
      leOfHom (CategoryTheory.nerve.homEquiv (exists_edge_of_homotopyCategory_hom j.hom).choose)
    exact Set.mem_singleton_iff.1 (h1 (Set.mem_singleton α))
  exact not_small_type.{0, 0} (small_of_injective hInj)

/-- `nerve (Set (Type 0))` does NOT lie in `essSmallCatRexKappa.{0} ℵ₀`. -/
theorem not_mem_essSmallCatRexKappa_largePowerPoset :
    catInfinity.vertexEquiv.symm LargePowerPosetQ ∉
      (essSmallCatRexKappa.{0} Cardinal.aleph0).obj (op ⦋0⦌) := by
  rw [essSmallCatRexKappa_eq_inf]
  intro hMem
  have hid : ∀ C : SmallQuasicategory.{1},
      IsEssentiallySmallQuasicategory.{0} C.1 → True := fun _ _ ↦ trivial
  have hEss := (mem_catInfinitySubcategory_zero_iff hid
    (catInfinity.vertexEquiv.symm LargePowerPosetQ)).1 hMem.2
  have hV : catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm LargePowerPosetQ) =
      LargePowerPosetQ :=
    catInfinity.vertexEquiv.apply_symm_apply LargePowerPosetQ
  rw [hV] at hEss
  exact not_isEssentiallySmall_largePowerPoset hEss

/-- Strict subcomplex inclusion `essSmallCatRexKappa.{0} ℵ₀ < largeCatRexKappa.{0} ℵ₀`. -/
theorem essSmallCatRexKappa_lt_largeCatRexKappa :
    essSmallCatRexKappa.{0} Cardinal.aleph0 < largeCatRexKappa.{0} Cardinal.aleph0 := by
  have hle : essSmallCatRexKappa.{0} Cardinal.aleph0 ≤ largeCatRexKappa.{0} Cardinal.aleph0 := by
    rw [essSmallCatRexKappa_eq_inf]; exact inf_le_left
  exact lt_of_le_of_ne hle fun hEq ↦
    not_mem_essSmallCatRexKappa_largePowerPoset (hEq ▸ mem_largeCatRexKappa_largePowerPoset)

end

end HigherToposTheory.Examples.CompactlyGeneratedDuality
