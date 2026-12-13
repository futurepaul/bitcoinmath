module

public import RhoFloor.SecpMC257ShardCore

/-!
# Wave 26B Shard 15: Morse `N₄` (`MC(Mul₄) = 9 > 8`) Kernel-Verified Affine Zero-Locus Tables

Pure `decide +kernel` certification of the 90 affine Pfaffian-obstruction directions (`n4Dirs`),
the 7-bit quadratic vanishing masks (`n4DirQMask`), and all `7 × 256 × 2 - 2 = 3,582` non-constant
rational-place zero-locus lookup slots (`n4LookupChunks`) for `RhoFloor.SecpBeyond256MCFloor`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.SecpMC257ShardCore

open RhoFloor.FullBasisGateElimFloor
open RhoFloor.GradedQuotientMCFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor

def n4Dirs : List (ℕ × List ℕ × ℕ × ℕ) := [
  (5, [1, 2, 4, 96, 160], 140, 2),
  (5, [6, 10, 16, 32, 64], 26, 2),
  (5, [2, 4, 8, 49, 81], 648, 2),
  (5, [2, 4, 48, 80, 152], 10, 2),
  (5, [3, 5, 9, 33, 65], 64, 2),
  (5, [2, 16, 32, 64, 132], 258, 2),
  (5, [3, 5, 9, 64, 128], 132, 3),
  (5, [3, 21, 32, 64, 128], 26, 2),
  (5, [1, 2, 4, 32, 72], 136, 2),
  (5, [1, 2, 4, 40, 64], 136, 2),
  (5, [1, 2, 32, 68, 128], 132, 2),
  (5, [1, 2, 36, 64, 128], 132, 2),
  (5, [1, 2, 36, 68, 128], 68, 2),
  (5, [1, 4, 32, 64, 130], 516, 2),
  (5, [1, 4, 32, 66, 130], 264, 2),
  (5, [1, 4, 34, 64, 128], 264, 3),
  (5, [1, 4, 34, 66, 128], 644, 3),
  (5, [1, 6, 32, 66, 128], 136, 2),
  (5, [2, 4, 8, 48, 81], 140, 2),
  (5, [2, 4, 8, 49, 80], 140, 2),
  (5, [2, 5, 48, 81, 145], 520, 1),
  (5, [2, 5, 49, 80, 145], 266, 1),
  (5, [2, 5, 49, 81, 145], 514, 1),
  (5, [3, 4, 48, 80, 145], 516, 1),
  (5, [3, 4, 48, 81, 145], 776, 2),
  (5, [3, 4, 49, 80, 145], 516, 1),
  (5, [3, 5, 33, 64, 129], 266, 2),
  (5, [4, 8, 48, 80, 144], 10, 3),
  (5, [4, 8, 48, 82, 144], 18, 2),
  (5, [6, 8, 48, 82, 146], 776, 3),
  (5, [10, 22, 38, 70, 134], 65, 2),
  (5, [2, 8, 48, 84, 144], 10, 2),
  (5, [2, 8, 52, 80, 144], 396, 3),
  (5, [2, 4, 8, 80, 160], 136, 2),
  (5, [2, 5, 48, 80, 145], 4, 1),
  (5, [3, 5, 25, 32, 73], 530, 2),
  (5, [3, 5, 48, 81, 144], 34, 2),
  (5, [2, 8, 52, 84, 144], 42, 2),
  (5, [3, 12, 32, 69, 133], 552, 2),
  (5, [4, 8, 50, 82, 144], 4, 2),
  (5, [6, 9, 32, 67, 128], 664, 2),
  (5, [6, 8, 18, 32, 64], 8, 3),
  (5, [1, 6, 34, 66, 130], 12, 2),
  (5, [2, 4, 56, 88, 144], 10, 2),
  (5, [6, 9, 16, 35, 64], 664, 1),
  (5, [2, 4, 32, 64, 128], 36, 3),
  (5, [3, 5, 16, 32, 64], 26, 1),
  (5, [5, 10, 32, 64, 128], 36, 2),
  (5, [3, 5, 9, 96, 160], 132, 2),
  (5, [4, 10, 50, 80, 146], 266, 2),
  (5, [6, 9, 35, 67, 131], 546, 2),
  (5, [6, 10, 32, 67, 131], 10, 2),
  (5, [2, 12, 52, 84, 148], 10, 2),
  (5, [1, 2, 36, 64, 132], 516, 2),
  (5, [6, 8, 18, 34, 66], 258, 2),
  (6, [1, 6, 10, 18, 34, 64], 16392, 1),
  (6, [2, 5, 9, 49, 80, 144], 13444, 1),
  (6, [3, 4, 9, 16, 33, 65], 8452, 1),
  (5, [1, 2, 48, 80, 144], 10, 1),
  (5, [1, 4, 50, 82, 146], 524, 2),
  (5, [3, 5, 9, 16, 32], 132, 1),
  (5, [6, 10, 18, 32, 64], 18, 2),
  (5, [6, 10, 35, 67, 128], 520, 3),
  (6, [1, 4, 8, 50, 80, 146], 20, 1),
  (6, [1, 4, 10, 48, 82, 144], 20, 1),
  (6, [1, 6, 8, 16, 32, 64], 1032, 1),
  (6, [1, 6, 10, 16, 34, 64], 16392, 1),
  (6, [2, 4, 9, 17, 33, 64], 16388, 1),
  (6, [2, 4, 9, 32, 65, 129], 8708, 2),
  (6, [2, 5, 9, 48, 80, 144], 1108, 1),
  (6, [2, 5, 9, 48, 81, 144], 17424, 1),
  (6, [2, 5, 9, 49, 81, 144], 1160, 1),
  (6, [3, 4, 9, 48, 81, 144], 21636, 1),
  (6, [3, 4, 9, 49, 80, 144], 1160, 1),
  (6, [3, 5, 8, 16, 33, 65], 9220, 1),
  (6, [3, 5, 9, 17, 32, 65], 9220, 2),
  (7, [1, 2, 4, 8, 16, 96, 128], 65552, 1),
  (7, [1, 2, 4, 8, 32, 80, 144], 32776, 1),
  (7, [1, 2, 4, 8, 48, 64, 144], 32808, 1),
  (6, [1, 2, 8, 16, 32, 68], 16392, 1),
  (6, [1, 2, 8, 16, 36, 68], 8200, 1),
  (6, [1, 2, 12, 20, 32, 64], 8200, 1),
  (6, [1, 6, 8, 16, 34, 66], 8960, 1),
  (6, [1, 6, 8, 18, 32, 66], 1032, 1),
  (6, [1, 6, 8, 18, 34, 64], 1032, 1),
  (6, [3, 4, 8, 16, 33, 64], 16, 2),
  (6, [3, 4, 8, 16, 33, 65], 9220, 1),
  (6, [3, 4, 9, 16, 32, 64], 900, 1),
  (6, [3, 4, 9, 17, 32, 64], 516, 1),
  (6, [3, 5, 8, 16, 33, 64], 20484, 1)
]

def n4LookupChunks : List ℕ := [
  0x101010001020100450145003a043a00570157002f022f00050105000008000007010700410241002f012f003a043a001b011b001b021b000101010000000000,
  0x60106003d023d001601160007040700070107002f022f002d012d000008000029012900290229001601160007040700070107003b023b000201020000100000,
  0x601060042024200380138000b040b00490149000f020f002c012c0009080900590159002c022c00200120000b040b00550155000f020f001301130006200600,
  0x601060037023700140114000b040b00180118000f020f0043014300090809001d011d001d021d00140114000b040b00180118000f020f001201120006100600,
  0x2401240011021100460146000a040a004801480040024000280128000808080024012400110211001f011f000a040a001c011c001c021c00120112003c403c00,
  0x4b014b0011021100150115000a040a00190119003102310028012800080808002301230011021100150115000a040a00190119003f023f001301130021102100,
  0x40104003e023e00470147000c040c0039013900100210002b012b002b082b004a014a0052025200250125000c040c002701270010021000020102004c204c00,
  0x40104003e023e00220122000c040c00170117001002100003010300030803003601360036023600220122000c040c0017011700100210003e013e0002100200,
  0x1010100010201000501050005040500170117000d020d0003010300030803002e012e00410241000501050005040500170117000d020d000101010001800100,
  0x3d013d003d023d004701470051045100580158000d020d002b012b002b082b0029012900290229002501250025042500270127000d020d000201020004100400,
  0x1a011a0042024200150115003504350019011900310231002c012c00090809001a011a002c022c001501150035043500190119003f023f001301130021202100,
  0x1a011a00370237004601460035043500480148004002400043014300090809001a011a00540254001f011f001f041f001c011c001c021c00120112004e104e00,
  0x3c013c00330233001401140026042600180118000e020e0044014400080808001d011d001d021d00140114004f044f00180118000e020e00120112003c403c00,
  0x4b014b00330233003801380026042600490149000e020e00440144000808080023012300530253002001200020042000260126000e020e00130113004d104d00,
  0x40104002a022a001601160034043400390139003b023b0032013200000800004a014a002a022a001601160050045000560156003b023b000201020000200000,
  0x40104002a022a00450145003a043a001e011e001e021e003201320000080000360136002a022a001e011e001e041e001b011b001b021b000301030000100000,
  0x10201000102010034013405340534012f122f102f022f00001800100008000029012903290329012f012f002f112f101b021b001b021b002d0100102d110000,
  0x10101030103010134043400340434002f102f122f022f00001000180008000029022900290229002f012f002f102f111b011b031b031b0100102d002d100000,
  0x6010600061106100b140b100b040b000f120f100f020f0009180910090809001d011d031d031d010b140b100b040b000f120f100f020f000630061006200600,
  0x6010600061006110b100b140b040b000f100f120f020f0009100918090809001d021d001d021d000b100b140b040b000f100f120f020f000610063006200600,
  0x11121110110211000a140a100a040a003101310331033101081808100808080011121110110211000a140a100a040a001c021c001c021c002101211121112101,
  0x11101112110211000a100a140a040a003102310031023100081008180808080011101112110211000a100a140a040a001c011c031c031c012110210021102100,
  0x4010400041104100c140c100c040c001012101010021000030103090309030136013603360336010c140c100c040c0010121010100210000201021002110200,
  0x4010400041004110c100c140c040c001010101210021000030803000308030036023600360236000c100c140c040c0010101012100210000211020002100201,
  0x10201000102010005040500050405000d120d100d020d000308030003080300290129032903290105040500050405000d120d100d020d000180010001800100,
  0x10101030103010105010505050505010d100d120d020d000301030903090301290229002902290005010505050505010d100d120d020d000101018101810101,
  0x1a011a001a111a103514351035043500310231003102310009180910090809001a011a001a111a101f011f051f051f011c011c031c031c012120210021202100,
  0x1a011a001a101a113510351435043500310131033103310109100918090809001a011a001a101a111f041f001f041f001c021c001c021c002101212121212101,
  0x331233103302330026142610260426000e120e100e020e0008180810080808001d021d001d021d0020012005200520010e120e100e020e003301330033113310,
  0x331033123302330026102614260426000e100e120e020e0008100818080808001d011d031d031d0120042000200420000e100e120e020e003301330033103311,
  0x40104000411041034043400340434001e011e031e031e0100180010000800002a122a102a022a001e011e051e051e011b011b031b031b010030001000200000,
  0x40104000410041134013405340534011e021e001e021e0000100018000800002a102a122a022a001e041e001e041e001b021b001b021b000010003000200000,
  0x101010001020100050805090508050c170817090d080d0a018101802e080000018101800182018005090508050c0508170917080d0a0d08010101002e880000,
  0x29812980298229801601160007040700070107000d080d0a028102800010000029012900290229001601160007040700070107000d0a0d080201020000100000,
  0x1a081a092c822c80150815090b040b00190819090f020f0013811380090809001a091a082c022c00150915080b040b00190919080f020f001301130009880980,
  0x1a081a0937023700140114000b040b00180118000f020f0012811280090809001a091a0837823780140114000b040b00180118000f020f001201120009880980,
  0x2401240011021100140814090a040a00180818090e080e0a12811280080808002401240011021100140914080a040a00180918080e0a0e081201120008880880,
  0x2381238011021100150115000a040a00190119000e080e0a13811380080808002301230011021100150115000a040a00190119000e0a0e081301130008880880,
  0x40104002a082a0a160816090c040c0039013900100210000281028000080028048104802a0a2a08160916080c040c0039813980100210000201020000280008,
  0x40104002a082a0a220122000c040c0017011700100210000308030900080018048104802a0a2a08220122000c040c0017011700100210000301030000180008,
  0x1010100010201000501050005040500170117000d020d000180018100082e0001800181018001820501050005040500170117000d020d00010101002e800008,
  0x2980298129802982160816090708070c070807090d020d000280028100080018290129002902290016091608070c0708070907080d020d000201020000180008,
  0x1a011a002c802c82150115000b080b0c190119000f080f0a13801381090809001a011a002c022c00150115000b0c0b08190119000f0a0f081301130009800988,
  0x1a011a0037023700140814090b080b0c180818090f080f0a12801281090809001a011a0037803782140914080b0c0b08180918080f0a0f081201120009800988,
  0x240824091108110a140114000a080a0c180118000e020e00128012810808080024092408110a1108140114000a0c0a08180118000e020e001201120008800888,
  0x238023811108110a150815090a080a0c190819090e020e00138013810808080023012300110a1108150915080a0c0a08190919080e020e001301130008800888,
  0x40104002a022a00160116000c080c0c390139001008100a0280028100200000048004812a022a00160116000c0c0c0839803981100a10080201020000200000,
  0x40104002a022a00220822090c080c0c170817091008100a0301030000100000048004812a022a00220922080c0c0c0817091708100a10080309030800100000,
  0x1020100010201000508050c0508050c0d180d1a0d080d0a2d0100102d1100000182018001820180050c0508050c05080d1a0d180d0a0d082d0100102d110000,
  0x101010301030101050d05090509050d0d1a0d180d080d0a00102d002d10000001810183018301810509050d050d05090d180d1a0d0a0d0800102d002d100000,
  0x1a081a091a181a190b140b100b040b000f120f100f020f0009180910090809001a091a081a191a180b140b100b040b000f120f100f020f000998099009880980,
  0x1a081a091a191a180b100b140b040b000f100f120f020f0009100918090809001a091a081a181a190b100b140b040b000f100f120f020f000990099809880980,
  0x11121110110211000a140a100a040a000e180e1a0e080e0a081808100808080011121110110211000a140a100a040a000e1a0e180e0a0e080898089008880880,
  0x11101112110211000a100a140a040a000e1a0e180e080e0a081008180808080011101112110211000a100a140a040a000e180e1a0e0a0e080890089808880880,
  0x4010400041104100c140c100c040c001012101010021000001800380008002804810480049104900c140c100c040c0010121010100210000038001800280008,
  0x4010400041004110c100c140c040c001010101210021000003800180008002804810480049004910c100c140c040c0010101012100210000018003800280008,
  0x10201000102010005040500050405000d120d100d020d0000182d0900082d19018001820180018205040500050405000d120d100d020d002d0900182d190008,
  0x10101030103010105010505050505010d100d120d020d002d08001800082d18018301810181018305010505050505010d100d120d020d0000182d082d180008,
  0x1a011a001a111a100b180b1c0b080b0c0f180f1a0f080f0a09180910090809001a011a001a111a100b1c0b180b0c0b080f1a0f180f0a0f080990099809800988,
  0x1a011a001a101a110b1c0b180b080b0c0f1a0f180f080f0a09100918090809001a011a001a101a110b180b1c0b0c0b080f180f1a0f0a0f080998099009800988,
  0x1118111a1108110a0a180a1c0a080a0c0e120e100e020e000818081008080800111a1118110a11080a1c0a180a0c0a080e120e100e020e000890089808800888,
  0x111a11181108110a0a1c0a180a080a0c0e100e120e020e0008100818080808001118111a110a11080a180a1c0a0c0a080e100e120e020e000898089008800888,
  0x4010400041104100c180c1c0c080c0c1018101a1008100a003000100020000004800481049004910c1c0c180c0c0c08101a1018100a10080030001000200000,
  0x4010400041004110c1c0c180c080c0c101a10181008100a001000300020000004800481049104900c180c1c0c0c0c081018101a100a10080010003000200000,
  0x30010010010301001b121b101b111b101e011e041e021e01320132020008000000180010320232011e011e021e041e011b011b001b021b000103010030110000,
  0x100020021002111601160007050700070507001610161132013202000800000010001832023201160116000705070007050700161016110201020000300000,
  0x620060013111310380138002604260120142010201120102c032c0023082301230123082c032c00200120002004200026012604381138101301130006200600,
  0x610060012101211140114001810181118011800141014111d101d121d101d111d011d001d021d00140114001810181118011800141014111201120006100600,
  0x24012400121112101c121c101c111c101f141f101f111f10280328002411241024012400280328001f011f001f041f001c011c001c021c001201120024112410,
  0x21102120131013111501150019101911190119001510151128032800230923002309230028032800150115001910191119011900151015111301130021302100,
  0x401041002110210271227102711271025142510251125102b012b002b082b002b182b102b112b10250125002504250027012700270227000201020004110400,
  0x1010181010201012201220017101711170117002210221103010300030803000310031803100311220122001710171117011700221022110101010201810101,
  0x1800100010301002201220017111710170117002211221003010300030803000318031003110310220122001711171017011700221122100103010001800100,
  0x411040002100211271027122710271125102514251025112b012b002b082b002b102b182b102b11250125002504250027012700270227000201020004100401,
  0x21202110131113101501150019111910190119001511151028012802230823012301230828022801150115001911191019011900151115101301130021302100,
  0x24012400121012111c101c121c101c111f101f141f101f11280128022410241124012400280228011f011f001f041f001c011c001c021c001201120024102411,
  0x601061112111210140114001811181018011800141114101d121d101d111d101d011d001d021d00140114001811181018011800141114101201120006110601,
  0x601062113101311380138002605260020102014201020112c012c0223092300230923002c022c01200120002004200026052600381038111301130006210601,
  0x200010021102101601160007040701070107041611161032033200000800000018001032033200160116000704070107010704161116100201020000300000,
  0x103000010201011b101b121b101b111e051e001e031e00320332000008000000100018320332001e031e001e051e001b011b001b021b000101010230100000,
  0x30010020303100101b121b101b121b101e021e041e021e04003800300008000000280020001800101e041e021e041e021b021b001b021b003011003030210000,
  0x30010020001030311b131b111b111b131e011e071e071e01003000380008000000280020001000181e011e071e071e011b011b031b031b010030301130210000,
  0x620060006300610261126142604260120142010201420101d111d131d131d111d011d031d031d01200420002004200026012604261426110630061006200600,
  0x620060006100630261426112604260120152011201120151d101d121d101d121d021d001d021d00200120052005200126012604261126140610063006200600,
  0x21112121212121111c121c101c121c101f141f101f141f10280328002813281028132810280328001f041f001f041f001c021c001c021c002101213121312101,
  0x21102120211021201c131c111c111c131f151f111f111f15280328002810281328102813280328001f011f051f051f011c011c031c031c012130210021302100,
  0x1010181018101012712271027122710251425102514251003010309030903010311031903190311250425002504250027022700270227000101018101810101,
  0x1020182010201822713271127112713251525112511251503080300030803000310031803100318250125052505250127012703270327010182010201820102,
  0x1800100018001002711271327132711251125152515251103080300030803000318031003180310250125052505250127012703270327010180010001800100,
  0x1830103010301832710271227102712251025142510251403010309030903010319031103110319250425002504250027022700270227000103018301830103,
  0x21202110212021101c111c131c131c111f111f151f151f11280128022812281128112812280228011f011f051f051f011c011c031c031c012130210021302100,
  0x21212111211121211c101c121c101c121f101f141f101f14280128022811281228122811280228011f041f001f041f001c021c001c021c002101213121312101,
  0x601062106310611261526102605260020112015201520111d121d101d121d101d021d001d021d00200120052005200126052600261526100611063106210601,
  0x601062106110631261026152605260020102014201020141d131d111d111d131d011d031d031d01200420002004200026052600261026150631061106210601,
  0x203000303000101b111b131b131b111e051e031e031e05003000380008000000200028001800101e031e051e051e031b011b031b031b010030301030200000,
  0x203000001030301b101b121b101b121e061e001e061e00003800300008000000200028001000181e061e001e061e001b021b001b021b003010003030200000,
  0x2e8900100103010022082209171917181708170922192218018301802e0900002e0900100183018022092208171817191709170822182219010301002e890000,
  0x100020021002111601160007050700070507001610161102900291003000000010002002810280160116000705070007050700161016110201020000300000,
  0x23882381131113101508150919191918190819091519151813911390230823012301230813811380150915081918191919091908151815191301130023812388,
  0x24082409121012111401140018101811180118001410141112901291241824192409240812811280140114001810181118011800141014111201120024192418,
  0x24012400121112101408140918191818180818091419141812911290241124102401240012811280140914081818181918091808141814191201120024112410,
  0x23892380131013111501150019101911190119001510151113901391230923002309230013811380150115001910191119011900151015111301130023892380,
  0x28001802110210160816090708070d0708070d161916180291029000080038001800280281028016091608070d0708070d0708161816190201020000380008,
  0x182e8101020101220122001710171117011700221022110182018100082e012e0100180181018222012200171017111701170022102211010101022e810008,
  0x2e80001801030100220122001711171017011700221122100180018300082e0000182e000180018322012200171117101701170022112210010301002e800008,
  0x18002802100211160816090709070c070c0709161816190291029000080038002800180280028116091608070c07090709070c161916180201020000380008,
  0x23812388131113101501150019111910190119001511151013901391230823012301230813801381150115001911191019011900151115101301130023882381,
  0x24012400121012111408140918181819180818091418141912911290241024112401240012801281140914081819181818091808141914181201120024102411,
  0x24082409121112101401140018111810180118001411141012901291241924182409240812801281140114001811181018011800141114101201120024182419,
  0x23802389131013111508150919181919190819091518151913911390230923002309230013801381150915081919191819091908151915181301130023802389,
  0x200010021102101601160007040701070107041611161002900291003000000020001002800281160116000704070107010704161116100201020000300000,
  0x102e880102010122082209171817191708170922182219018101822e08000000102e080182018122092208171917181709170822192218010101022e880000
]

/-- Lexicographic pair index `0 ≤ idx < d*(d-1)/2` for `0 ≤ i < j < d`. -/
def n4PairIdx (d i j : ℕ) : ℕ :=
  i * (2 * d - 1 - i) / 2 + (j - i - 1)

/-- O(1) alternating bilinear form of `n4Mul r` on 8-bit vectors `u, v : ℕ`. -/
def n4Bilin (r u v : ℕ) : Bool :=
  let u0 := u.testBit 0; let u1 := u.testBit 1; let u2 := u.testBit 2; let u3 := u.testBit 3
  let u4 := u.testBit 4; let u5 := u.testBit 5; let u6 := u.testBit 6; let u7 := u.testBit 7
  let v0 := v.testBit 0; let v1 := v.testBit 1; let v2 := v.testBit 2; let v3 := v.testBit 3
  let v4 := v.testBit 4; let v5 := v.testBit 5; let v6 := v.testBit 6; let v7 := v.testBit 7
  match r with
  | 0 => xor (u0 && v4) (v0 && u4)
  | 1 => xor (xor (u0 && v5) (v0 && u5)) (xor (u1 && v4) (v1 && u4))
  | 2 => xor (xor (xor (u0 && v6) (v0 && u6)) (xor (u1 && v5) (v1 && u5))) (xor (u2 && v4) (v2 && u4))
  | 3 => xor (xor (xor (u0 && v7) (v0 && u7)) (xor (u1 && v6) (v1 && u6)))
             (xor (xor (u2 && v5) (v2 && u5)) (xor (u3 && v4) (v3 && u4)))
  | 4 => xor (xor (xor (u1 && v7) (v1 && u7)) (xor (u2 && v6) (v2 && u6))) (xor (u3 && v5) (v3 && u5))
  | 5 => xor (xor (u2 && v7) (v2 && u7)) (xor (u3 && v6) (v3 && u6))
  | 6 => xor (u3 && v7) (v3 && u7)
  | _ => false

/-- O(1) alternating bilinear form of `n4QuadPart qm` on 8-bit vectors `u, v : ℕ`. -/
def n4QBilin (qm u v : ℕ) : Bool :=
  let u0 := u.testBit 0; let u1 := u.testBit 1; let u2 := u.testBit 2; let u3 := u.testBit 3
  let u4 := u.testBit 4; let u5 := u.testBit 5; let u6 := u.testBit 6; let u7 := u.testBit 7
  let v0 := v.testBit 0; let v1 := v.testBit 1; let v2 := v.testBit 2; let v3 := v.testBit 3
  let v4 := v.testBit 4; let v5 := v.testBit 5; let v6 := v.testBit 6; let v7 := v.testBit 7
  let ux := xor (xor u0 u1) (xor u2 u3)
  let uy := xor (xor u4 u5) (xor u6 u7)
  let vx := xor (xor v0 v1) (xor v2 v3)
  let vy := xor (xor v4 v5) (xor v6 v7)
  xor (xor (if qm.testBit 0 then xor (u0 && v4) (v0 && u4) else false)
           (if qm.testBit 1 then xor (u3 && v7) (v3 && u7) else false))
      (if qm.testBit 2 then xor (ux && vy) (vx && uy) else false)

/-- Reference Boolean evaluator for `n4RatElem qm l c (encodeNat 8 z)`. -/
def n4EvalRatBool (qm l c z : ℕ) : Bool :=
  let z0 := z.testBit 0; let z1 := z.testBit 1; let z2 := z.testBit 2; let z3 := z.testBit 3
  let z4 := z.testBit 4; let z5 := z.testBit 5; let z6 := z.testBit 6; let z7 := z.testBit 7
  let q0 := if qm.testBit 0 then z0 && z4 else false
  let q1 := if qm.testBit 1 then z3 && z7 else false
  let q2 := if qm.testBit 2 then (xor (xor z0 z1) (xor z2 z3)) && (xor (xor z4 z5) (xor z6 z7)) else false
  let lz := l &&& z
  let lin := xor (xor (xor (lz.testBit 0) (lz.testBit 1)) (xor (lz.testBit 2) (lz.testBit 3)))
                 (xor (xor (lz.testBit 4) (lz.testBit 5)) (xor (lz.testBit 6) (lz.testBit 7)))
  xor (xor (xor (xor (c % 2 == 1) q0) q1) q2) lin

/-- Fast bitmask-parity evaluator agreeing with `n4EvalRatBool` on all `qm < 8, l < 256, c < 2, z < 256`. -/
def n4EvalRatFast (qm l c z : ℕ) : Bool :=
  let p := (0x6996966996696996966969966996966996696996699696696996966996696996 >>> (l &&& z)) &&& 1
  let q0 := if (qm &&& 1) != 0 && (z &&& 17) == 17 then 1 else 0
  let q1 := if (qm &&& 2) != 0 && (z &&& 136) == 136 then 1 else 0
  let q2 := if (qm &&& 4) != 0 && (((0x6996 >>> (z &&& 15)) &&& (0x6996 >>> (z >>> 4)) &&& 1) == 1) then 1 else 0
  ((c ^^^ p ^^^ q0 ^^^ q1 ^^^ q2) &&& 1) == 1

/-- Bitmask of alternating bilinear form of `n4Mul r` on direction basis `vs` (length `d`). -/
def n4DirCW (d : ℕ) (vs : List ℕ) (r : ℕ) : ℕ :=
  (List.range d).foldl (fun acc i =>
    (List.range d).foldl (fun acc2 j =>
      if i < j && n4Bilin r (vs.getD i 0) (vs.getD j 0) then
        acc2 ||| (1 <<< n4PairIdx d i j)
      else acc2) acc) 0

/-- Precomputed 4-element subsets with their 6 pair indices `(a, b, c, e, pab, pce, pac, pbe, pae, pbc)` for `d ∈ {5, 6, 7}`. -/
def n4Quads (d : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match d with
  | 5 => [
      (0, 1, 2, 3, 0, 7, 1, 5, 2, 4), (0, 1, 2, 4, 0, 8, 1, 6, 3, 4), (0, 1, 3, 4, 0, 9, 2, 6, 3, 5),
      (0, 2, 3, 4, 1, 9, 2, 8, 3, 7), (1, 2, 3, 4, 4, 9, 5, 8, 6, 7)
    ]
  | 6 => [
      (0, 1, 2, 3, 0, 9, 1, 6, 2, 5), (0, 1, 2, 4, 0, 10, 1, 7, 3, 5), (0, 1, 2, 5, 0, 11, 1, 8, 4, 5),
      (0, 1, 3, 4, 0, 12, 2, 7, 3, 6), (0, 1, 3, 5, 0, 13, 2, 8, 4, 6),
      (0, 1, 4, 5, 0, 14, 3, 8, 4, 7), (0, 2, 3, 4, 1, 12, 2, 10, 3, 9), (0, 2, 3, 5, 1, 13, 2, 11, 4, 9),
      (0, 2, 4, 5, 1, 14, 3, 11, 4, 10), (0, 3, 4, 5, 2, 14, 3, 13, 4, 12),
      (1, 2, 3, 4, 5, 12, 6, 10, 7, 9), (1, 2, 3, 5, 5, 13, 6, 11, 8, 9), (1, 2, 4, 5, 5, 14, 7, 11, 8, 10),
      (1, 3, 4, 5, 6, 14, 7, 13, 8, 12), (2, 3, 4, 5, 9, 14, 10, 13, 11, 12)
    ]
  | 7 => [
      (0, 1, 2, 3, 0, 11, 1, 7, 2, 6), (0, 1, 2, 4, 0, 12, 1, 8, 3, 6), (0, 1, 2, 5, 0, 13, 1, 9, 4, 6),
      (0, 1, 2, 6, 0, 14, 1, 10, 5, 6), (0, 1, 3, 4, 0, 15, 2, 8, 3, 7),
      (0, 1, 3, 5, 0, 16, 2, 9, 4, 7), (0, 1, 3, 6, 0, 17, 2, 10, 5, 7), (0, 1, 4, 5, 0, 18, 3, 9, 4, 8),
      (0, 1, 4, 6, 0, 19, 3, 10, 5, 8), (0, 1, 5, 6, 0, 20, 4, 10, 5, 9),
      (0, 2, 3, 4, 1, 15, 2, 12, 3, 11), (0, 2, 3, 5, 1, 16, 2, 13, 4, 11), (0, 2, 3, 6, 1, 17, 2, 14, 5, 11),
      (0, 2, 4, 5, 1, 18, 3, 13, 4, 12), (0, 2, 4, 6, 1, 19, 3, 14, 5, 12),
      (0, 2, 5, 6, 1, 20, 4, 14, 5, 13), (0, 3, 4, 5, 2, 18, 3, 16, 4, 15), (0, 3, 4, 6, 2, 19, 3, 17, 5, 15),
      (0, 3, 5, 6, 2, 20, 4, 17, 5, 16), (0, 4, 5, 6, 3, 20, 4, 19, 5, 18),
      (1, 2, 3, 4, 6, 15, 7, 12, 8, 11), (1, 2, 3, 5, 6, 16, 7, 13, 9, 11), (1, 2, 3, 6, 6, 17, 7, 14, 10, 11),
      (1, 2, 4, 5, 6, 18, 8, 13, 9, 12), (1, 2, 4, 6, 6, 19, 8, 14, 10, 12),
      (1, 2, 5, 6, 6, 20, 9, 14, 10, 13), (1, 3, 4, 5, 7, 18, 8, 16, 9, 15), (1, 3, 4, 6, 7, 19, 8, 17, 10, 15),
      (1, 3, 5, 6, 7, 20, 9, 17, 10, 16), (1, 4, 5, 6, 8, 20, 9, 19, 10, 18),
      (2, 3, 4, 5, 11, 18, 12, 16, 13, 15), (2, 3, 4, 6, 11, 19, 12, 17, 14, 15), (2, 3, 5, 6, 11, 20, 13, 17, 14, 16),
      (2, 4, 5, 6, 12, 20, 13, 19, 14, 18), (3, 4, 5, 6, 15, 20, 16, 19, 17, 18)
    ]
  | _ => []

theorem n4Quads_valid :
    ([5, 6, 7].all fun d =>
      (n4Quads d).all fun (a, b, c, e, pab, pce, pac, pbe, pae, pbc) =>
        decide (a < b) && decide (b < c) && decide (c < e) && decide (e < d) &&
        (pab == n4PairIdx d a b) && (pce == n4PairIdx d c e) &&
        (pac == n4PairIdx d a c) && (pbe == n4PairIdx d b e) &&
        (pae == n4PairIdx d a e) && (pbc == n4PairIdx d b c)) = true := by
  decide

/-- Check whether every 4×4 Pfaffian of the alternating `d × d` form `w` vanishes (short-circuiting). -/
def n4IsRkLe2 (d w : ℕ) : Bool :=
  (n4Quads d).all fun (_, _, _, _, pab, pce, pac, pbe, pae, pbc) =>
    !(xor (xor (w.testBit pab && w.testBit pce) (w.testBit pac && w.testBit pbe))
          (w.testBit pae && w.testBit pbc))

/-- 7-bit mask per direction `di < 90`: bit `qm` is `1` iff `n4QBilin qm` vanishes on all pairs of `n4Dirs[di]`. -/
def n4DirQMask : List ℕ := [
  127, 127, 127, 127, 127, 15, 51, 85, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  85, 85, 85, 85, 85, 85, 85, 85, 15, 51, 51, 51, 51, 51, 51, 51, 85, 85,
  85, 51, 51, 51, 51, 15, 15, 51, 85, 15, 85, 51, 51, 51, 51, 51, 51, 15,
  15, 5, 17, 5, 85, 85, 85, 15, 51, 17, 17, 5, 5, 5, 3, 17, 17, 17,
  17, 17, 5, 5, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
]

/-- Fast bit-folding parity of `x < 2^21` (equivalent to `parity21 x`). -/
def fastPar21 (x : ℕ) : Bool :=
  let a := x ^^^ (x >>> 16)
  let b := a ^^^ (a >>> 8)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 2)
  ((d ^^^ (d >>> 1)) &&& 1) == 1

/-- Reference popcount-mod-2 parity of `x < 2^21`. -/
def parity21 (x : ℕ) : Bool :=
  (natPopcount 21 x) % 2 == 1

def n4MaskXor (mask : ℕ) (cw : List ℕ) : ℕ :=
  let w0 := if mask.testBit 0 then cw.getD 0 0 else 0
  let w1 := if mask.testBit 1 then cw.getD 1 0 else 0
  let w2 := if mask.testBit 2 then cw.getD 2 0 else 0
  let w3 := if mask.testBit 3 then cw.getD 3 0 else 0
  let w4 := if mask.testBit 4 then cw.getD 4 0 else 0
  let w5 := if mask.testBit 5 then cw.getD 5 0 else 0
  let w6 := if mask.testBit 6 then cw.getD 6 0 else 0
  (((w0 ^^^ w1) ^^^ (w2 ^^^ w3)) ^^^ ((w4 ^^^ w5) ^^^ w6))

def n4CheckW (d psi w : ℕ) : Bool :=
  if fastPar21 (psi &&& w) then !n4IsRkLe2 d w else true

def n4CheckMasksAux (d psi c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ → ℕ → Bool
  | 0, w => n4CheckW d psi w
  | k + 1, w =>
    let ck := match k with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6
    n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 k w &&
    n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 k (w ^^^ ck)

def n4CheckDirFast (entry : ℕ × List ℕ × ℕ × ℕ) : Bool :=
  let (d, vs, psi, witR) := entry
  if !(5 ≤ d && d ≤ 7 && vs.length == d && witR < 7) then false
  else
    let c0 := n4DirCW d vs 0; let c1 := n4DirCW d vs 1; let c2 := n4DirCW d vs 2
    let c3 := n4DirCW d vs 3; let c4 := n4DirCW d vs 4; let c5 := n4DirCW d vs 5
    let c6 := n4DirCW d vs 6
    let cwWit := match witR with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6
    if !fastPar21 (psi &&& cwWit) then false
    else n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 7 0

def n4CheckAllDirs : Bool :=
  n4Dirs.length == 90 && n4Dirs.all n4CheckDirFast

def n4CheckDirQMask : Bool :=
  (List.range 90).all fun di =>
    let (d, vs, _, _) := n4Dirs.getD di (0, [], 0, 0)
    let qmask := n4DirQMask.getD di 0
    (List.range 7).all fun qm =>
      !(qmask.testBit qm) ||
        (List.range d).all fun i =>
          (List.range d).all fun j =>
            if i < j then !n4QBilin qm (vs.getD i 0) (vs.getD j 0) else true

def n4Lookup (qm l c : ℕ) : ℕ :=
  let slot := qm * 512 + l * 2 + c
  (n4LookupChunks.getD (slot / 32) 0 >>> (16 * (slot % 32))) &&& 65535

def n4CheckLookupSlot (qm l c : ℕ) : Bool :=
  if qm == 0 && l == 0 then true
  else
    let val := n4Lookup qm l c
    let di := val >>> 8
    let b := val &&& 255
    if !(di < n4Dirs.length) then false
    else if !((n4DirQMask.getD di 0).testBit qm) then false
    else
      let (_, vs, _, _) := n4Dirs.getD di (0, [], 0, 0)
      if n4EvalRatFast qm l c b then false
      else vs.all fun v => !n4EvalRatFast qm l c (b ^^^ v)

def n4CheckAllLookup : Bool :=
  (List.range 7).all fun qm =>
    (List.range 256).all fun l =>
      n4CheckLookupSlot qm l 0 && n4CheckLookupSlot qm l 1

theorem n4Dirs_vs_lt_256 :
    n4Dirs.all (fun e => e.2.1.all (fun v => decide (v < 256))) = true := by
  decide

theorem n4Dirs_all_valid : n4CheckAllDirs = true := by
  decide +kernel

theorem n4DirQMask_all_valid : n4CheckDirQMask = true := by
  decide +kernel

theorem n4Lookup_all_zero : n4CheckAllLookup = true := by
  decide +kernel

private theorem parity8_mask_ok :
    ((List.range 256).all fun x =>
      (((0x6996966996696996966969966996966996696996699696696996966996696996 >>> x) &&& 1) == 1) ==
      xor (xor (xor (x.testBit 0) (x.testBit 1)) (xor (x.testBit 2) (x.testBit 3)))
          (xor (xor (x.testBit 4) (x.testBit 5)) (xor (x.testBit 6) (x.testBit 7)))) = true := by
  decide +kernel

private theorem quad_fast_ok :
    ((List.range 8).all fun qm =>
      (List.range 256).all fun z =>
        let z0 := z.testBit 0; let z1 := z.testBit 1; let z2 := z.testBit 2; let z3 := z.testBit 3
        let z4 := z.testBit 4; let z5 := z.testBit 5; let z6 := z.testBit 6; let z7 := z.testBit 7
        let q0 := if qm.testBit 0 then z0 && z4 else false
        let q1 := if qm.testBit 1 then z3 && z7 else false
        let q2 := if qm.testBit 2 then (xor (xor z0 z1) (xor z2 z3)) && (xor (xor z4 z5) (xor z6 z7)) else false
        let f0 := if (qm &&& 1) != 0 && (z &&& 17) == 17 then 1 else 0
        let f1 := if (qm &&& 2) != 0 && (z &&& 136) == 136 then 1 else 0
        let f2 := if (qm &&& 4) != 0 && (((0x6996 >>> (z &&& 15)) &&& (0x6996 >>> (z >>> 4)) &&& 1) == 1) then 1 else 0
        (((f0 ^^^ f1 ^^^ f2) &&& 1) == 1) == xor (xor q0 q1) q2) = true := by
  decide +kernel

theorem n4EvalRatFast_eq (qm l c z : ℕ) (hqm : qm < 8) (_hl : l < 256) (hz : z < 256) :
    n4EvalRatFast qm l c z = n4EvalRatBool qm l c z := by
  have hlz : l &&& z < 256 := Nat.and_lt_two_pow (n := 8) l hz
  have hp := beq_iff_eq.mp (List.all_eq_true.mp parity8_mask_ok (l &&& z) (List.mem_range.mpr hlz))
  have hq := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp quad_fast_ok qm (List.mem_range.mpr hqm)) z (List.mem_range.mpr hz))
  unfold n4EvalRatFast n4EvalRatBool
  dsimp only at hp hq ⊢
  set p := (0x6996966996696996966969966996966996696996699696696996966996696996 >>> (l &&& z)) &&& 1
  set f0 := if (qm &&& 1) != 0 && (z &&& 17) == 17 then 1 else 0
  set f1 := if (qm &&& 2) != 0 && (z &&& 136) == 136 then 1 else 0
  set f2 := if (qm &&& 4) != 0 && (((0x6996 >>> (z &&& 15)) &&& (0x6996 >>> (z >>> 4)) &&& 1) == 1) then 1 else 0
  rw [← hp]
  have hreassoc : ∀ a b c d e : Bool, ((((a ^^ b) ^^ c) ^^ d) ^^ e) = ((a ^^ ((b ^^ c) ^^ d)) ^^ e) := by decide
  rw [hreassoc, ← hq]
  have hbit : ∀ n : ℕ, ((n &&& 1) == 1) = n.testBit 0 := fun n => by
    rw [Nat.testBit_zero, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hcbit : (c % 2 == 1) = c.testBit 0 := by
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  have hpbit : (p == 1) = p.testBit 0 := by
    have hp1 : p = (p &&& 1) := by dsimp only [p]; simp
    conv_lhs => rw [hp1]
    rw [hbit]
  rw [hbit, hbit, hpbit, hcbit]
  simp only [Nat.testBit_xor]
  cases c.testBit 0 <;> cases p.testBit 0 <;> cases f0.testBit 0 <;> cases f1.testBit 0 <;> cases f2.testBit 0 <;> rfl

theorem fastPar21_eq_parity21 (x : ℕ) (hx : x < 2 ^ 21) : fastPar21 x = parity21 x := by
  have hbit1 : ∀ n : ℕ, ((n &&& 1) == 1) = n.testBit 0 := fun n => by
    rw [Nat.testBit_zero, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hhi : ∀ k : ℕ, 21 ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (i := 21) (by decide) hk))
  have hfp : fastPar21 x =
      xor (xor (xor (xor (x.testBit 0) (x.testBit 1)) (xor (x.testBit 2) (x.testBit 3)))
               (xor (xor (x.testBit 4) (x.testBit 5)) (xor (x.testBit 6) (x.testBit 7))))
          (xor (xor (xor (xor (x.testBit 8) (x.testBit 9)) (xor (x.testBit 10) (x.testBit 11)))
                    (xor (xor (x.testBit 12) (x.testBit 13)) (xor (x.testBit 14) (x.testBit 15))))
               (xor (xor (xor (x.testBit 16) (x.testBit 17)) (xor (x.testBit 18) (x.testBit 19)))
                    (x.testBit 20))) := by
    unfold fastPar21
    dsimp only
    rw [hbit1]
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight,
      hhi 21 (by decide), hhi 22 (by decide), hhi 23 (by decide), hhi 24 (by decide),
      hhi 25 (by decide), hhi 26 (by decide), hhi 27 (by decide), hhi 28 (by decide),
      hhi 29 (by decide), hhi 30 (by decide), hhi 31 (by decide),
      Bool.xor_false]
    -- Match the 21 bits via `boolToZ2` + `ring`!
    have hinj : ∀ u v : Bool, boolToZ2 u = boolToZ2 v → u = v := by decide
    apply hinj
    simp only [boolToZ2_xor_sc]
    ring
  have hpop : parity21 x =
      xor (xor (xor (xor (x.testBit 0) (x.testBit 1)) (xor (x.testBit 2) (x.testBit 3)))
               (xor (xor (x.testBit 4) (x.testBit 5)) (xor (x.testBit 6) (x.testBit 7))))
          (xor (xor (xor (xor (x.testBit 8) (x.testBit 9)) (xor (x.testBit 10) (x.testBit 11)))
                    (xor (xor (x.testBit 12) (x.testBit 13)) (xor (x.testBit 14) (x.testBit 15))))
               (xor (xor (xor (x.testBit 16) (x.testBit 17)) (xor (x.testBit 18) (x.testBit 19)))
                    (x.testBit 20))) := by
    have hinj : ∀ u v : Bool, boolToZ2 u = boolToZ2 v → u = v := by decide
    apply hinj
    have hp2 : ∀ k : ℕ, ((natPopcount k x : ℕ) : ZMod 2) =
        ∑ t : Fin k, boolToZ2 (x.testBit t.val) := by
      intro k; induction k with
      | zero => simp [natPopcount]
      | succ k ih =>
          rw [natPopcount, Fin.sum_univ_castSucc, Nat.cast_add, ih]
          congr 1; simp only [Fin.val_last]; cases x.testBit k <;> decide
    have hpar : boolToZ2 (parity21 x) = ((natPopcount 21 x : ℕ) : ZMod 2) := by
      unfold parity21
      rcases Nat.mod_two_eq_zero_or_one (natPopcount 21 x) with h0 | h1
      · rw [h0]; simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, boolToZ2]
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
        rw [hq, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
      · rw [h1]; simp only [beq_self_eq_true, boolToZ2]
        have hrem : natPopcount 21 x = 2 * (natPopcount 21 x / 2) + 1 := by omega
        rw [hrem, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]; rfl
    rw [hpar, hp2 21]
    have hfr21 : List.finRange 21 =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
    rw [Fin.sum_univ_def, hfr21]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, boolToZ2_xor_sc]
    change boolToZ2 (x.testBit 0) + (boolToZ2 (x.testBit 1) + (boolToZ2 (x.testBit 2) +
      (boolToZ2 (x.testBit 3) + (boolToZ2 (x.testBit 4) + (boolToZ2 (x.testBit 5) +
      (boolToZ2 (x.testBit 6) + (boolToZ2 (x.testBit 7) + (boolToZ2 (x.testBit 8) +
      (boolToZ2 (x.testBit 9) + (boolToZ2 (x.testBit 10) + (boolToZ2 (x.testBit 11) +
      (boolToZ2 (x.testBit 12) + (boolToZ2 (x.testBit 13) + (boolToZ2 (x.testBit 14) +
      (boolToZ2 (x.testBit 15) + (boolToZ2 (x.testBit 16) + (boolToZ2 (x.testBit 17) +
      (boolToZ2 (x.testBit 18) + (boolToZ2 (x.testBit 19) + boolToZ2 (x.testBit 20)))))))))))))))))))) = _
    ring
  rw [hfp, hpop]

theorem n4CheckMasksAux_sound (d psi c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 7 0 = true →
    ∀ mask : ℕ, mask < 128 →
      n4CheckW d psi
        ((((if mask.testBit 0 then c0 else 0) ^^^ (if mask.testBit 1 then c1 else 0)) ^^^
          ((if mask.testBit 2 then c2 else 0) ^^^ (if mask.testBit 3 then c3 else 0))) ^^^
         (((if mask.testBit 4 then c4 else 0) ^^^ (if mask.testBit 5 then c5 else 0)) ^^^
          (if mask.testBit 6 then c6 else 0))) = true := by
  intro h mask _
  unfold n4CheckMasksAux at h
  simp only [Bool.and_eq_true] at h
  have hstep : ∀ (k : ℕ) (w : ℕ) (b : Bool),
      let ck := match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6
      (n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 k w = true ∧
       n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 k (w ^^^ ck) = true) →
      n4CheckMasksAux d psi c0 c1 c2 c3 c4 c5 c6 k (w ^^^ if b then ck else 0) = true := by
    intro k w b ck ⟨h0, h1⟩
    cases b
    · simpa using h0
    · simpa using h1
  have h6 := hstep 6 0 (mask.testBit 6) h
  unfold n4CheckMasksAux at h6; simp only [Bool.and_eq_true] at h6
  have h5 := hstep 5 _ (mask.testBit 5) h6
  unfold n4CheckMasksAux at h5; simp only [Bool.and_eq_true] at h5
  have h4 := hstep 4 _ (mask.testBit 4) h5
  unfold n4CheckMasksAux at h4; simp only [Bool.and_eq_true] at h4
  have h3 := hstep 3 _ (mask.testBit 3) h4
  unfold n4CheckMasksAux at h3; simp only [Bool.and_eq_true] at h3
  have h2 := hstep 2 _ (mask.testBit 2) h3
  unfold n4CheckMasksAux at h2; simp only [Bool.and_eq_true] at h2
  have h1 := hstep 1 _ (mask.testBit 1) h2
  unfold n4CheckMasksAux at h1; simp only [Bool.and_eq_true] at h1
  have h0 := hstep 0 _ (mask.testBit 0) h1
  unfold n4CheckMasksAux at h0
  change n4CheckW d psi
      (((((((0 ^^^ (if mask.testBit 6 = true then c6 else 0)) ^^^
            (if mask.testBit 5 = true then c5 else 0)) ^^^
           (if mask.testBit 4 = true then c4 else 0)) ^^^
          (if mask.testBit 3 = true then c3 else 0)) ^^^
         (if mask.testBit 2 = true then c2 else 0)) ^^^
        (if mask.testBit 1 = true then c1 else 0)) ^^^
       (if mask.testBit 0 = true then c0 else 0)) = true at h0
  have heq :
      (((((((0 ^^^ (if mask.testBit 6 = true then c6 else 0)) ^^^
            (if mask.testBit 5 = true then c5 else 0)) ^^^
           (if mask.testBit 4 = true then c4 else 0)) ^^^
          (if mask.testBit 3 = true then c3 else 0)) ^^^
         (if mask.testBit 2 = true then c2 else 0)) ^^^
        (if mask.testBit 1 = true then c1 else 0)) ^^^
       (if mask.testBit 0 = true then c0 else 0)) =
      ((((if mask.testBit 0 = true then c0 else 0) ^^^ (if mask.testBit 1 = true then c1 else 0)) ^^^
        ((if mask.testBit 2 = true then c2 else 0) ^^^ (if mask.testBit 3 = true then c3 else 0))) ^^^
       (((if mask.testBit 4 = true then c4 else 0) ^^^ (if mask.testBit 5 = true then c5 else 0)) ^^^
        (if mask.testBit 6 = true then c6 else 0))) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, Nat.zero_testBit, Bool.false_xor]
    cases (if mask.testBit 0 = true then c0 else 0).testBit t <;>
    cases (if mask.testBit 1 = true then c1 else 0).testBit t <;>
    cases (if mask.testBit 2 = true then c2 else 0).testBit t <;>
    cases (if mask.testBit 3 = true then c3 else 0).testBit t <;>
    cases (if mask.testBit 4 = true then c4 else 0).testBit t <;>
    cases (if mask.testBit 5 = true then c5 else 0).testBit t <;>
    cases (if mask.testBit 6 = true then c6 else 0).testBit t <;> rfl
  rwa [heq] at h0

end RhoFloor.SecpMC257ShardCore
